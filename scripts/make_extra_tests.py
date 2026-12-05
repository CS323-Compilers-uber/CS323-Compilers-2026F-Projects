#!/usr/bin/env python3
"""Build regression tests (written for Project 5) in the official CASES format.

Expected outputs come from an independent oracle: SPL is a C subset, so each
program is compiled as C by clang-19 (-fwrapv: wrapping int arithmetic, like
LLVM add/sub/mul) and linked with the same runtime/runtime.c. The only syntax
without a C equivalent is ^, so every ^ is rewritten by hand into
__spl_pow(...) calls (listed per test). Tests whose result depends on
evaluation order, which C leaves unspecified, give their expected output by
hand instead.

Writes testcases/project6/extra/in/*.in and testcases/project6/extra/out/*.out.
"""
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from caseio import pack, pack_output  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "testcases/project6/extra"
CLANG = "clang-19"
C_PRELUDE = "int read(void);\nint write(int);\nint __spl_pow(int, int);\n"


def spl(text):
    return textwrap.dedent(text).lstrip("\n")


TESTS = {}

TESTS["x01_arithmetic"] = dict(
    source=spl("""
        int main0() {
            int a;
            int b;
            a = read();
            b = read();
            write(a + b);
            write(a - b);
            write(a * b);
            write(a / b);
            write(a % b);
            write(-a + +b);
            write(!a);
            write(!b == 0);
            write(a < b);
            write(a <= b);
            write(a > b);
            write(a >= b);
            write(a == b);
            write(a != b);
            write(a * 2 + b * 3 - (a - b) / 2 % 3);
            write(2 ^ 3 ^ 2);
            write(-2 ^ 2);
            write(2 ^ -1);
            write((a % 5) ^ 3);
            write(2 ^ b ^ 0);
            write(2147483647 + a - a + 1);
            write(-(a - b) * -(b - a));
            return 0;
        }
        """),
    c_rewrites=[("2 ^ 3 ^ 2", "__spl_pow(2, __spl_pow(3, 2))"),
                ("-2 ^ 2", "-__spl_pow(2, 2)"),
                ("2 ^ -1", "__spl_pow(2, -1)"),
                ("(a % 5) ^ 3", "__spl_pow((a % 5), 3)"),
                ("2 ^ b ^ 0", "__spl_pow(2, __spl_pow(b, 0))")],
    inputs=["7 3", "-7 3", "7 -3", "-7 -3", "0 5", "100 7", "-1 1", "13 13",
            "2147483647 2", "-2147483647 -1"])

TESTS["x02_short_circuit"] = dict(
    source=spl("""
        int count;
        int touch(int v) {
            count = count + 1;
            write(v);
            return v;
        }
        int main0() {
            int x;
            int y;
            x = read();
            y = read();
            count = 0;
            write(touch(x) && touch(y));
            write(touch(x) || touch(y));
            write(count);
            write(0 && (x = 1));
            write(x);
            write(1 || (x = 2));
            write(x);
            write((x && y) || (!x && !y));
            write(x > 0 && y > 0 || x < 0 && y < 0);
            write(5 && 3);
            write(0 || -7);
            if (x && touch(y)) {
                write(100);
            } else {
                write(200);
            }
            while (count < 6 && touch(count)) {
                count = count + 1;
            }
            write(count);
            return 0;
        }
        """),
    inputs=["0 0", "0 5", "5 0", "3 4", "-2 -3", "-2 3", "1 1", "0 -1", "7 0", "-5 -5"])

TESTS["x03_scope"] = dict(
    source=spl("""
        int x;
        int y;
        int show(int x) {
            write(x);
            {
                int x;
                x = 100;
                write(x);
            }
            write(x);
            return x;
        }
        int main0() {
            x = read();
            y = 10;
            write(show(x + 1));
            write(y);
            int y;
            y = read();
            write(y);
            {
                int x;
                x = y * 2;
                write(x);
                {
                    int y;
                    y = x + 1;
                    write(y);
                }
                write(y);
            }
            write(x);
            int i;
            i = 0;
            while (i < 3) {
                int t;
                t = i * 10 + x;
                write(t);
                i = i + 1;
            }
            if (x > 0) {
                int x;
                x = -1;
                write(x);
            }
            write(x);
            return 0;
        }
        """),
    inputs=["1 2", "-5 7", "0 0", "10 -10", "3 3", "-1 100", "42 1", "7 -7", "100 50", "-9 -9"])

TESTS["x04_recursion"] = dict(
    source=spl("""
        int fact(int n) {
            if (n <= 1) {
                return 1;
            }
            return n * fact(n - 1);
        }
        int fib(int n) {
            if (n < 2) {
                return n;
            }
            return fib(n - 1) + fib(n - 2);
        }
        int ack(int m, int n) {
            if (m == 0) {
                return n + 1;
            }
            if (n == 0) {
                return ack(m - 1, 1);
            }
            return ack(m - 1, ack(m, n - 1));
        }
        int hanoi(int n) {
            if (n == 0) {
                return 0;
            }
            return 2 * hanoi(n - 1) + 1;
        }
        int power(int b, int e) {
            int half;
            if (e == 0) {
                return 1;
            }
            half = power(b, e / 2);
            if (e % 2 == 0) {
                return half * half;
            } else {
                return half * half * b;
            }
        }
        int digits(int n) {
            if (n < 10) {
                return n;
            }
            return n % 10 + digits(n / 10);
        }
        int main0() {
            int n;
            n = read();
            write(fact(n));
            write(fib(n));
            write(ack(2, n));
            write(hanoi(n));
            write(power(3, n));
            write(digits(fact(n)));
            return 0;
        }
        """),
    inputs=["0", "1", "2", "3", "5", "7", "10", "12", "13", "20"])

TESTS["x05_arrays"] = dict(
    source=spl("""
        int data[10];
        int sortArr(int a[10], int n) {
            int i;
            int j;
            int t;
            i = 0;
            while (i < n) {
                j = 0;
                while (j < n - 1 - i) {
                    if (a[j] > a[j + 1]) {
                        t = a[j];
                        a[j] = a[j + 1];
                        a[j + 1] = t;
                    }
                    j = j + 1;
                }
                i = i + 1;
            }
            return 0;
        }
        int sumArr(int a[10]) {
            int s;
            int i;
            s = 0;
            i = 0;
            while (i < 10) {
                s = s + a[i];
                i = i + 1;
            }
            return s;
        }
        int main0() {
            int i;
            int j;
            int k;
            int m[3][3];
            int sq[3][3];
            int local[10];
            i = 0;
            while (i < 10) {
                data[i] = read();
                local[i] = data[i] * 2;
                i = i + 1;
            }
            sortArr(data, 10);
            i = 0;
            while (i < 10) {
                write(data[i]);
                i = i + 1;
            }
            write(sumArr(data));
            write(sumArr(local));
            i = 0;
            while (i < 3) {
                j = 0;
                while (j < 3) {
                    m[i][j] = data[i * 3 + j] % 7;
                    j = j + 1;
                }
                i = i + 1;
            }
            i = 0;
            while (i < 3) {
                j = 0;
                while (j < 3) {
                    sq[i][j] = 0;
                    k = 0;
                    while (k < 3) {
                        sq[i][j] = sq[i][j] + m[i][k] * m[k][j];
                        k = k + 1;
                    }
                    write(sq[i][j]);
                    j = j + 1;
                }
                i = i + 1;
            }
            local[data[0] % 10 * 0 + 9] = 77;
            write(local[9]);
            return 0;
        }
        """),
    inputs=["5 3 8 1 9 2 7 4 6 0", "10 9 8 7 6 5 4 3 2 1", "1 1 1 1 1 1 1 1 1 1",
            "-5 4 -3 2 -1 0 1 -2 3 -4", "100 -100 50 -50 25 -25 12 -12 6 -6",
            "0 0 0 0 0 0 0 0 0 1", "42 17 99 3 64 8 27 81 5 33", "1 2 3 4 5 6 7 8 9 10",
            "-1 -2 -3 -4 -5 -6 -7 -8 -9 -10", "13 26 39 52 65 78 91 104 117 130"])

TESTS["x06_structs"] = dict(
    source=spl("""
        struct Point {
            int x;
            int y;
        };
        struct Box {
            struct Point corner[2];
            int tag;
            int hist[3];
        };
        struct Box gbox;
        struct Point shift(struct Point p, int d) {
            p.x = p.x + d;
            p.y = p.y - d;
            return p;
        }
        int area(struct Box b) {
            int w;
            int h;
            w = b.corner[1].x - b.corner[0].x;
            h = b.corner[1].y - b.corner[0].y;
            b.tag = 999;
            return w * h;
        }
        int fill(int h[3], int v) {
            h[0] = v;
            h[1] = v + 1;
            h[2] = v + 2;
            return h[0] + h[1] + h[2];
        }
        struct Point origin() {
            struct Point o;
            o.x = 0;
            o.y = 0;
            return o;
        }
        int main0() {
            struct Point a;
            struct Point b;
            struct Box box;
            int d;
            a.x = read();
            a.y = read();
            d = read();
            b = a;
            b.x = b.x + 1;
            write(a.x);
            write(b.x);
            b = shift(a, d);
            write(a.x);
            write(a.y);
            write(b.x);
            write(b.y);
            box.corner[0] = origin();
            box.corner[1] = shift(shift(a, d), d);
            box.tag = 5;
            write(area(box));
            write(box.tag);
            write(fill(box.hist, d));
            write(box.hist[2]);
            gbox = box;
            gbox.corner[0].x = 42;
            write(box.corner[0].x);
            write(gbox.corner[0].x);
            write(gbox.corner[1].y);
            write(shift(a, 1).x + origin().y);
            struct Point c = shift(b, 0);
            write(c.x == b.x && c.y == b.y);
            return 0;
        }
        """),
    inputs=["1 2 3", "0 0 0", "-5 5 2", "10 20 -4", "7 7 7", "100 -100 1",
            "3 -8 10", "-1 -1 -1", "50 60 70", "2 4 8"])

TESTS["x07_control"] = dict(
    source=spl("""
        int classify(int n) {
            if (n < 0) {
                return -1;
            } else {
                if (n == 0) {
                    return 0;
                }
            }
            return 1;
            write(12345);
        }
        int firstDivisor(int n) {
            int d;
            d = 2;
            while (d * d <= n) {
                if (n % d == 0) {
                    return d;
                }
                d = d + 1;
            }
            return n;
        }
        int collatz(int n) {
            int steps;
            steps = 0;
            while (n != 1) {
                if (n % 2 == 0) {
                    n = n / 2;
                } else {
                    n = 3 * n + 1;
                }
                steps = steps + 1;
            }
            return steps;
        }
        int main0() {
            int n;
            int i;
            n = read();
            write(classify(n));
            write(classify(-n));
            if (n > 1) {
                write(firstDivisor(n));
                write(collatz(n));
            } else {
                write(0);
            }
            i = 0;
            while (1) {
                if (i >= 3) {
                    write(i);
                    return 0;
                }
                i = i + 1;
            }
            write(-1);
            return 1;
        }
        """),
    inputs=["-5", "0", "1", "2", "7", "12", "27", "97", "100", "1024"])

TESTS["x09_algorithms"] = dict(
    source=spl("""
        int sieve[200];
        int countPrimes(int n) {
            int i;
            int j;
            int c;
            i = 2;
            while (i <= n) {
                sieve[i] = 1;
                i = i + 1;
            }
            i = 2;
            while (i * i <= n) {
                if (sieve[i]) {
                    j = i * i;
                    while (j <= n) {
                        sieve[j] = 0;
                        j = j + i;
                    }
                }
                i = i + 1;
            }
            c = 0;
            i = 2;
            while (i <= n) {
                c = c + sieve[i];
                i = i + 1;
            }
            return c;
        }
        int gcd(int a, int b) {
            if (b == 0) {
                return a;
            }
            return gcd(b, a % b);
        }
        int search(int a[8], int key) {
            int lo;
            int hi;
            int mid;
            lo = 0;
            hi = 7;
            while (lo <= hi) {
                mid = (lo + hi) / 2;
                if (a[mid] == key) {
                    return mid;
                }
                if (a[mid] < key) {
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            return -1;
        }
        int main0() {
            int n;
            int a;
            int b;
            int key;
            int arr[8];
            int i;
            n = read();
            a = read();
            b = read();
            key = read();
            write(countPrimes(n));
            write(gcd(a, b));
            write(a / gcd(a, b) * b);
            i = 0;
            while (i < 8) {
                arr[i] = i * i - 3;
                i = i + 1;
            }
            write(search(arr, key));
            return 0;
        }
        """),
    inputs=["10 12 18 1", "2 7 13 -3", "100 100 75 46", "199 1 1 33", "50 270 192 6",
            "3 17 51 13", "30 1024 768 22", "77 35 49 0", "150 81 27 -2", "199 360 84 49"])

TESTS["x10_globals"] = dict(
    source=spl("""
        struct Node {
            int value;
            int next;
        };
        struct Empty {
        };
        struct Node pool[5];
        int counter;
        int matrix[2][3];
        int bump() {
            counter = counter + 1;
            return counter;
        }
        int main0() {
            int i;
            int head;
            struct Empty e;
            struct Empty f;
            e = f;
            write(counter);
            write(matrix[1][2]);
            write(pool[4].value + pool[4].next);
            i = 0;
            while (i < 5) {
                pool[i].value = read();
                pool[i].next = i + 1;
                i = i + 1;
            }
            pool[4].next = -1;
            head = 0;
            while (head != -1) {
                write(pool[head].value);
                head = pool[head].next;
            }
            i = bump();
            matrix[i - 1][i + 1] = 9;
            write(matrix[0][2]);
            write(counter);
            {
                int counter;
                counter = 50;
                write(counter + bump());
            }
            write(counter);
            return 0;
        }
        """),
    inputs=["1 2 3 4 5", "5 4 3 2 1", "0 0 0 0 0", "-1 -2 -3 -4 -5", "10 20 30 40 50",
            "7 0 7 0 7", "100 -100 100 -100 100", "3 1 4 1 5", "9 2 6 5 3", "8 9 7 9 3"])

TESTS["x11_loops"] = dict(
    source=spl("""
        int main0() {
            int n;
            int i;
            int j;
            int s;
            int a[1000];
            n = read();
            i = 0;
            while (i < 1000) {
                a[i] = i % 13;
                i = i + 1;
            }
            s = 0;
            i = 0;
            while (i < n) {
                j = 0;
                while (j < 1000) {
                    s = s + a[j] * (i % 7) - j % 3;
                    j = j + 1;
                }
                i = i + 1;
            }
            write(s);
            return 0;
        }
        """),
    inputs=["0", "1", "2", "10", "100", "500", "1000", "2000", "2500", "3000"])


# ---- hand-written expectations (evaluation order is unspecified in C) ----

TESTS["x13_counted_loops"] = dict(
    # Project 6 optimizer shapes: counted loops with dynamic starts and bounds,
    # steps 1-3, < and <=, bounds near INT_MAX, values used after the loop,
    # a global counter in a loop, and small recursive functions.
    source=spl("""
        int g[64];
        int hits;

        int fib(int n) {
            if (n < 2) {
                return n;
            }
            return fib(n - 1) + fib(n - 2);
        }

        int place(int row, int n) {
            if (row == n) {
                return 1;
            }
            int count = 0;
            int c = 0;
            while (c < n) {
                if (!g[c] && !g[16 + row + c] && !g[40 + row - c + n]) {
                    g[c] = 1;
                    g[16 + row + c] = 1;
                    g[40 + row - c + n] = 1;
                    count = count + place(row + 1, n);
                    g[c] = 0;
                    g[16 + row + c] = 0;
                    g[40 + row - c + n] = 0;
                }
                c = c + 1;
            }
            return count;
        }

        int main0() {
            int a = read();
            int b = read();
            int s = 0;
            int i = a;
            while (i < b) {
                s = s * 3 + i;
                i = i + 1;
            }
            write(s);
            write(i);
            int last = 0;
            i = a;
            while (i <= b - 3) {
                last = i;
                s = s + i * i;
                i = i + 2;
            }
            write(s);
            write(last);
            write(i);
            int t = 0;
            i = a;
            while (i < b - 2) {
                t = (t + i % 7) % 1000;
                hits = hits + 1;
                i = i + 3;
            }
            write(t);
            write(hits);
            write(i);
            write(fib(15));
            int q = 1;
            while (q <= 8) {
                write(place(0, q));
                q = q + 1;
            }
            return 0;
        }
        """),
    inputs=["2147483642 2147483647", "0 0", "0 1", "-5 13", "3 4", "1 100",
            "-2147483648 -2147483600", "10 3"])


def eval_order_expected(stdin):
    """Spec 6.2: operands and arguments left to right; for an assignment the
    target address (including its index) is computed before the right side."""
    r = [int(v) for v in stdin.split()]
    a = [0, 0, 0]
    a[r[4]] = r[5]
    lines = [r[0] - r[1], r[2] - r[3], *a, r[6], r[6], 1, 2, 3, 1 + 2 * 3, 4, 5, 4 - 5]
    return "".join(f"{v}\n" for v in lines)


TESTS["x08_eval_order"] = dict(
    source=spl("""
        int trace(int v) {
            write(v);
            return v;
        }
        int sub(int a, int b) {
            return a - b;
        }
        int main0() {
            int a[3];
            int x;
            int y;
            write(read() - read());
            write(sub(read(), read()));
            a[0] = 0;
            a[1] = 0;
            a[2] = 0;
            a[read()] = read();
            write(a[0]);
            write(a[1]);
            write(a[2]);
            x = y = read();
            write(x);
            write(y);
            write(trace(1) + trace(2) * trace(3));
            write(sub(trace(4), trace(5)));
            return 0;
        }
        """),
    inputs=["10 3 10 3 0 5 7", "3 10 3 10 1 6 8", "-4 -6 -4 -6 2 7 9", "0 0 0 0 0 0 0",
            "1 2 3 4 2 1 5", "100 1 1 100 1 -1 -1", "5 5 6 6 0 9 3", "-1 1 -1 1 2 2 2",
            "7 0 0 7 1 1 1", "8 4 4 8 0 -8 4"],
    expected=eval_order_expected)


def zero_init_expected(_stdin):
    """Design choice: a local is zeroed every time its declaration executes."""
    return "0\n0\n0\n"


TESTS["x12_local_zero_init"] = dict(
    source=spl("""
        int main0() {
            int i;
            i = 0;
            while (i < 3) {
                int k;
                int arr[2];
                write(k + arr[1]);
                k = 5;
                arr[1] = 7;
                i = i + 1;
            }
            return 0;
        }
        """),
    inputs=["", ""],
    expected=zero_init_expected)


def oracle_outputs(name, test, work):
    c_source = test["source"]
    for old, new in test.get("c_rewrites", []):
        assert old in c_source, f"{name}: rewrite target {old!r} not found"
        c_source = c_source.replace(old, new)
    assert "^" not in c_source, f"{name}: ^ left in C oracle source"
    c_file = work / f"{name}.c"
    exe = work / name
    c_file.write_text(C_PRELUDE + c_source)
    subprocess.run([CLANG, "-std=gnu11", "-O0", "-fwrapv", "-w", str(c_file),
                    str(ROOT / "runtime/runtime.c"), "-o", str(exe)], check=True)
    outputs = []
    for stdin in test["inputs"]:
        proc = subprocess.run([str(exe)], input=stdin_bytes(stdin), capture_output=True, timeout=10)
        assert proc.returncode == 0, f"{name}: oracle exited with {proc.returncode}"
        outputs.append(proc.stdout)
    return outputs


def stdin_bytes(stdin):
    return (stdin + "\n").encode() if stdin else b""


def main():
    (OUT_DIR / "in").mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "out").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        for name, test in TESTS.items():
            if "expected" in test:
                outputs = [test["expected"](s).encode() for s in test["inputs"]]
                origin = "hand-written"
            else:
                outputs = oracle_outputs(name, test, Path(tmp))
                origin = "C oracle"
            source = test["source"].encode()
            inputs = [stdin_bytes(s) for s in test["inputs"]]
            (OUT_DIR / "in" / f"{name}.in").write_bytes(pack(source, inputs))
            (OUT_DIR / "out" / f"{name}.out").write_bytes(pack_output(outputs))
            print(f"[EXTRA] {name}: {len(inputs)} runs, expected from {origin}")


if __name__ == "__main__":
    main()
