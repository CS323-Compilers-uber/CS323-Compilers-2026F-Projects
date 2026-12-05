#!/usr/bin/env python3
"""Differential testing of the optimizer against C.

Generates random SPL programs that are also valid C (^ is printed as
__spl_pow in the C version) and free of undefined behaviour: array indices
are reduced into range, divisors are never 0 or -1, loops are bounded,
every local is initialized, and expressions have no side effects (calls
happen only as whole statements), so C's unspecified evaluation order does
not matter. The C version (clang-19 -O0 -fwrapv, wrapping like LLVM) is the
oracle; our compiler's optimized output must print the same.

Usage: python3 scripts/fuzz.py [--count N] [--seed S] [--keep DIR]
(P6_JAR selects the compiler jar; default target/project.jar)
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PRELUDE = "int read(void);\nint write(int);\nint __spl_pow(int, int);\n"
CONSTS = [0, 1, 2, 3, 7, 8, 16, 31, 97, 1000, 100003, 1000003, 2147483647, -1, -2, -8, -97, 65536]
DIVISORS = [1, 2, 3, 4, 5, 7, 8, 10, 16, 97, 1024, 100003, 1000000007, -2, -3, -7, -16, -100003]


class Gen:
    def __init__(self, rng):
        self.r = rng
        self.counter = 0

    def fresh(self, base):
        self.counter += 1
        return f"{base}{self.counter}"

    # ---------------------------------------------------------------- expressions

    def const(self):
        v = self.r.choice(CONSTS + [self.r.randint(-50, 50)])
        if v < 0:
            return (f"(0 - {-v})", f"(0 - {-v})")
        return (str(v), str(v))

    def index(self, scope, size, depth):
        e = self.expr(scope, depth)
        s = f"(({e[0]}) % {size} + {size}) % {size}"
        c = f"(({e[1]}) % {size} + {size}) % {size}"
        return (s, c)

    def leaf(self, scope):
        r = self.r.random()
        if r < 0.3 or not scope["ints"]:
            return self.const()
        if r < 0.75:
            v = self.r.choice(scope["ints"])
            return (v, v)
        if r < 0.9:
            arr, size = self.r.choice(scope["arrays"])
            i = str(self.r.randint(0, size - 1))
            return (f"{arr}[{i}]", f"{arr}[{i}]")
        s = self.r.choice(scope["structs"])
        f = self.r.choice(["a", "b"])
        return (f"{s}.{f}", f"{s}.{f}")

    def expr(self, scope, depth):
        if depth <= 0 or self.r.random() < 0.25:
            return self.leaf(scope)
        d = depth - 1
        k = self.r.random()
        if k < 0.35:
            op = self.r.choice(["+", "-", "*", "+", "-"])
            a, b = self.expr(scope, d), self.expr(scope, d)
            return (f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})")
        if k < 0.5:
            op = self.r.choice(["/", "%"])
            a = self.expr(scope, d)
            if self.r.random() < 0.7:
                dv = self.r.choice(DIVISORS)
                ds = str(dv) if dv > 0 else f"(0 - {-dv})"
                return (f"({a[0]} {op} {ds})", f"({a[1]} {op} {ds})")
            b = self.expr(scope, d)
            sign = self.r.choice(["+ 8", "- 9"])
            return (f"({a[0]} {op} ({b[0]} % 7 {sign}))", f"({a[1]} {op} ({b[1]} % 7 {sign}))")
        if k < 0.65:
            op = self.r.choice(["<", "<=", ">", ">=", "==", "!="])
            a, b = self.expr(scope, d), self.expr(scope, d)
            return (f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})")
        if k < 0.75:
            op = self.r.choice(["&&", "||"])
            a, b = self.expr(scope, d), self.expr(scope, d)
            return (f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})")
        if k < 0.82:
            op = self.r.choice(["!", "-"])
            a = self.expr(scope, d)
            return (f"({op}{a[0]})", f"({op}{a[1]})")
        if k < 0.9:
            arr, size = self.r.choice(scope["arrays"])
            i = self.index(scope, size, d)
            return (f"{arr}[{i[0]}]", f"{arr}[{i[1]}]")
        if k < 0.95:
            a = self.expr(scope, d)
            if self.r.random() < 0.6:
                e = str(self.r.choice([0, 1, 2, 3, 4, 5, 7]))
                return (f"({a[0]} ^ {e})", f"__spl_pow({a[1]}, {e})")
            b = self.expr(scope, d)
            return (f"(2 ^ ({b[0]} % 40))", f"__spl_pow(2, ({b[1]} % 40))")
        m = scope["matrix"]
        i, j = self.index(scope, 4, d), self.index(scope, 5, d)
        return (f"{m}[{i[0]}][{j[0]}]", f"{m}[{i[1]}][{j[1]}]")

    # ---------------------------------------------------------------- statements

    def lvalue(self, scope, depth):
        r = self.r.random()
        if r < 0.5 and scope["assignable"]:
            v = self.r.choice(scope["assignable"])
            return (v, v)
        if r < 0.8:
            arr, size = self.r.choice(scope["arrays"])
            i = self.index(scope, size, depth)
            return (f"{arr}[{i[0]}]", f"{arr}[{i[1]}]")
        if r < 0.9:
            m = scope["matrix"]
            i, j = self.index(scope, 4, depth), self.index(scope, 5, depth)
            return (f"{m}[{i[0]}][{j[0]}]", f"{m}[{i[1]}][{j[1]}]")
        s = self.r.choice(scope["structs"])
        f = self.r.choice(["a", "b"])
        return (f"{s}.{f}", f"{s}.{f}")

    def block(self, scope, depth, n):
        inner = {k: list(v) if isinstance(v, list) else v for k, v in scope.items()}
        lines = [], []
        for _ in range(n):
            s = self.stmt(inner, depth)
            lines[0].extend(s[0])
            lines[1].extend(s[1])
        return lines

    def stmt(self, scope, depth):
        k = self.r.random()
        ed = self.r.randint(1, 3)
        if k < 0.3 or depth <= 0:
            lhs, e = self.lvalue(scope, 1), self.expr(scope, ed)
            return [f"{lhs[0]} = {e[0]};"], [f"{lhs[1]} = {e[1]};"]
        if k < 0.42:
            name = self.fresh("v")
            e = self.expr(scope, ed)
            scope["ints"].append(name)
            scope["assignable"].append(name)
            return [f"int {name} = {e[0]};"], [f"int {name} = {e[1]};"]
        if k < 0.6:
            c = self.expr(scope, ed)
            t = self.block(scope, depth - 1, self.r.randint(1, 3))
            if self.r.random() < 0.5:
                return ([f"if ({c[0]}) {{"] + t[0] + ["}"], [f"if ({c[1]}) {{"] + t[1] + ["}"])
            e = self.block(scope, depth - 1, self.r.randint(1, 3))
            return ([f"if ({c[0]}) {{"] + t[0] + ["} else {"] + e[0] + ["}"],
                    [f"if ({c[1]}) {{"] + t[1] + ["} else {"] + e[1] + ["}"])
        if k < 0.75:
            i = self.fresh("i")
            bound = self.r.randint(0, 12)
            start, step, op = "0", 1, "<"
            if self.r.random() < 0.4 and scope["ints"]:
                # Dynamic bounds, starts, steps and <= (counted-loop shapes); at most ~17 iterations.
                bound = f"({self.r.choice(scope['ints'])} % 9 + 4)"
                start = f"({self.r.choice(scope['ints'])} % 5)"
                step = self.r.choice([1, 2, 3])
                op = self.r.choice(["<", "<="])
            inner = dict(scope)
            inner["ints"] = scope["ints"] + [i]
            body = self.block(inner, depth - 1, self.r.randint(1, 4))
            cond_extra = ""
            if self.r.random() < 0.3:
                c = self.expr(scope, 1)
                cond_extra = c
            if cond_extra:
                head_s = f"while ({i} {op} {bound} && ({cond_extra[0]} || {i} < 3)) {{"
                head_c = f"while ({i} {op} {bound} && ({cond_extra[1]} || {i} < 3)) {{"
            else:
                head_s = head_c = f"while ({i} {op} {bound}) {{"
            return ([f"int {i} = {start};", head_s] + body[0] + [f"{i} = {i} + {step};", "}"],
                    [f"int {i} = {start};", head_c] + body[1] + [f"{i} = {i} + {step};", "}"])
        if k < 0.85 and scope["funcs"]:
            f, arity = self.r.choice(scope["funcs"])
            args = [self.expr(scope, 1) for _ in range(arity)]
            # A plain variable: C does not order the address of a[i] against the call.
            v = self.r.choice(scope["assignable"])
            lhs = (v, v)
            arr = scope["arrays"][0][0]
            return ([f"{lhs[0]} = {f}({', '.join(a[0] for a in args)}, {arr});"],
                    [f"{lhs[1]} = {f}({', '.join(a[1] for a in args)}, {arr});"])
        if k < 0.9:
            s1, s2 = self.r.sample(scope["structs"], 2) if len(scope["structs"]) > 1 else (scope["structs"][0],) * 2
            return [f"{s1} = {s2};"], [f"{s1} = {s2};"]
        e = self.expr(scope, ed)
        return [f"write({e[0]});"], [f"write({e[1]});"]

    # ---------------------------------------------------------------- program

    def program(self):
        spl, c = [], []

        def both(line):
            spl.append(line)
            c.append(line)

        both("struct P { int a; int b; int t[3]; };")
        both("int g0;")
        both("int g1;")
        both("int ga[16];")
        both("int gm[4][5];")
        both("struct P gs;")
        base = {"ints": ["g0", "g1"], "assignable": ["g0", "g1"], "arrays": [("ga", 16)],
                "matrix": "gm", "structs": ["gs"], "funcs": []}
        funcs = []
        for n in range(self.r.randint(1, 3)):
            name = f"f{n}"
            arity = self.r.randint(1, 3)
            params = [f"p{k}" for k in range(arity)]
            scope = {"ints": base["ints"] + params, "assignable": base["assignable"] + params,
                     "arrays": [("arr", 16), ("ga", 16)], "matrix": "gm", "structs": ["gs"],
                     "funcs": list(funcs)}
            body = self.block(scope, 2, self.r.randint(2, 5))
            ret = self.expr(scope, 2)
            header = f"int {name}({', '.join('int ' + p for p in params)}, int arr[16]) {{"
            spl.extend([header] + body[0] + [f"return {ret[0]};", "}"])
            c.extend([header] + body[1] + [f"return {ret[1]};", "}"])
            funcs.append((name, arity))
        # tail-recursive and plain recursive helpers
        both("int sumdown(int n, int acc) { if (n <= 0) { return acc; } return sumdown(n - 1, acc + n % 13); }")
        both("int fibr(int n) { if (n < 2) { return n; } return fibr(n - 1) + fibr(n - 2); }")
        both("int digs(int n) { if (n < 10) { return n; } return n % 10 + digs(n / 10); }")
        both("int prodr(int n) { if (n <= 1) { return 1; } return (n % 7 + 2) * prodr(n - 1); }")
        both("struct P bump(struct P s, int k) { s.a = s.a + k; s.t[k % 3] = s.b; return s; }")
        scope = {"ints": base["ints"] + ["x", "y", "z"], "assignable": base["assignable"] + ["x", "y", "z"],
                 "arrays": [("ga", 16), ("la", 8)], "matrix": "gm", "structs": ["gs", "ls"],
                 "funcs": funcs}
        body = self.block(scope, 3, self.r.randint(4, 9))
        main_s = ["int main0() {", "int x = read();", "int y = read();", "int z = read();",
                  "int la[8];", "struct P ls;", "int q = 0;",
                  "while (q < 8) { la[q] = q * x; q = q + 1; }",
                  "ls.a = x; ls.b = y; ls.t[0] = z; ls.t[1] = 0; ls.t[2] = 0;"]
        tail = ["g0 = g0 + sumdown(x % 50 + 50, 0);", "g1 = g1 + fibr((y % 8 + 8) % 8);", "g0 = g0 + digs((x % 100000 + 100000) % 100000) + prodr(z % 20);",
                "gs = bump(gs, (z % 3 + 3) % 3);", "ls = bump(ls, 1);",
                "write(g0); write(g1); write(x); write(y); write(z);",
                "write(gs.a); write(gs.b); write(gs.t[0]); write(gs.t[1]); write(gs.t[2]);",
                "write(ls.a); write(ls.t[1]);",
                "q = 0; while (q < 16) { write(ga[q]); q = q + 1; }",
                "q = 0; while (q < 20) { write(gm[q / 5][q % 5]); q = q + 1; }",
                "q = 0; while (q < 8) { write(la[q]); q = q + 1; }",
                "return 0;", "}"]
        spl.extend(main_s + body[0] + tail)
        c.extend(main_s + body[1] + tail)
        return "\n".join(spl) + "\n", PRELUDE + "\n".join(c) + "\n"


def run(argv, data=None, timeout=20):
    p = subprocess.run(argv, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--keep")
    args = ap.parse_args()
    antlr = os.environ.get("ANTLR_JAR", "/usr/local/share/antlr/antlr.jar")
    jar = os.environ.get("P6_JAR", f"{ROOT}/target/project.jar")
    holder = tempfile.TemporaryDirectory(prefix="cs323-p6-fuzz-")
    work = Path(holder.name)
    keep = Path(args.keep) if args.keep else None
    if keep:
        keep.mkdir(parents=True, exist_ok=True)
    failures = 0
    for n in range(args.count):
        seed = args.seed * 100000 + n
        spl_text, c_text = Gen(random.Random(seed)).program()
        spl, cfile, ll = work / "p.spl", work / "p.c", work / "p.ll"
        spl.write_text(spl_text)
        cfile.write_text(c_text)
        rc, out, err = run(["clang-19", "-O0", "-w", "-fwrapv", str(cfile), str(ROOT / "runtime/runtime.c"),
                            "-o", str(work / "c.exe")])
        if rc:
            print(f"[seed {seed}] oracle does not compile (generator bug): {err.decode()[:300]}")
            failures += 1
            continue
        rc, out, err = run(["java", "-Xmx256m", "-cp", f"{jar}:{antlr}",
                            "Main", "--emit-ir", str(spl)])
        problem = None
        if rc:
            problem = "compiler crashed: " + err.decode()[-600:]
        elif b"unoptimized IR" in err:
            # The safety net hid an optimizer defect: report it as a failure.
            problem = "optimizer fell back: " + err.decode()[-600:]
        else:
            ll.write_bytes(out)
            rc, _, err = run(["opt-19", "-passes=verify", "-disable-output", str(ll)])
            if rc:
                problem = "invalid IR: " + err.decode()[:600]
            else:
                rc, _, err = run(["clang-19", "-O0", str(ll), str(ROOT / "runtime/runtime.c"),
                                  "-o", str(work / "ours.exe")])
                if rc:
                    problem = "clang failed: " + err.decode()[:600]
        if problem is None:
            rng = random.Random(seed)
            for _ in range(3):
                data = " ".join(str(rng.choice([rng.randint(-100, 100), rng.randint(-2**31, 2**31 - 1)]))
                                for _ in range(3)).encode() + b"\n"
                rc1, exp, _ = run([str(work / "c.exe")], data)
                rc2, got, _ = run([str(work / "ours.exe")], data)
                if rc1 != rc2 or exp != got:
                    problem = f"wrong output for input {data!r}: rc {rc1}/{rc2}"
                    break
        if problem:
            failures += 1
            print(f"[seed {seed}] FAIL {problem}")
            if keep:
                (keep / f"fail_{seed}.spl").write_text(spl_text)
                (keep / f"fail_{seed}.c").write_text(c_text)
        elif (n + 1) % 25 == 0:
            print(f"  {n + 1}/{args.count} ok")
    print(f"fuzz: {args.count - failures}/{args.count} programs agree with the C oracle")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
