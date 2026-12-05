#!/usr/bin/env python3
"""Local performance suite: speedup S = T_base / T_ours, measured like the OJ.

For every testcases/project6/bench/NAME.spl with input NAME.in, our compiler
emits LLVM IR. The baseline is the same program compiled as C: NAME.c if it
exists, otherwise the SPL text itself, which is valid C after a prelude
(SPL's ^ has no C equivalent, so a program using it needs NAME.c). Both are
built with clang-19 -O0 and the fixed runtime. Each round runs both programs
once, alternating which goes first; outputs must match. S is the ratio of
average CPU times (as on the OJ); S(min) uses the fastest round of each,
which is steadier on a noisy machine. The summary is the geometric mean.

Usage: python3 scripts/bench.py [NAME_PREFIX ...] [--rounds N] [--core C] [--keep DIR]
"""
import argparse
import math
import os
import resource
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "testcases/project6/bench"
PRELUDE = "int read(void);\nint write(int);\nint __spl_pow(int, int);\n"


def run(argv, **kwargs):
    proc = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
    if proc.returncode:
        detail = proc.stderr.decode(errors="replace")[:2000]
        raise RuntimeError(f"{argv[0]} exited {proc.returncode}: {detail}")
    return proc.stdout


def cpu_seconds():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def timed(exe, data, core):
    before = cpu_seconds()
    proc = subprocess.run(["taskset", "-c", core, str(exe)], input=data,
                          stdout=subprocess.PIPE, timeout=120)
    spent = cpu_seconds() - before
    if proc.returncode:
        raise RuntimeError(f"{exe.name} exited {proc.returncode}")
    return spent, proc.stdout


def build(spl, work, antlr):
    name = spl.stem
    ll = work / f"{name}.ll"
    ll.write_bytes(run(["java", "-Xmx256m", "-cp", f"{ROOT}/target/project.jar:{antlr}",
                        "Main", "--emit-ir", str(spl)]))
    run(["opt-19", "-passes=verify", "-disable-output", str(ll)])
    ours = work / f"{name}.ours"
    run(["clang-19", "-O0", str(ll), str(ROOT / "runtime/runtime.c"), "-o", str(ours)])

    c_override = spl.with_suffix(".c")
    text = c_override.read_text() if c_override.exists() else spl.read_text()
    if not c_override.exists() and "^" in text:
        raise RuntimeError(f"{name}: uses ^, provide {c_override.name}")
    c_file = work / f"{name}.c"
    c_file.write_text(PRELUDE + text)
    base = work / f"{name}.base"
    run(["clang-19", "-O0", "-w", str(c_file), str(ROOT / "runtime/runtime.c"), "-o", str(base)])
    return base, ours


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("names", nargs="*")
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--core", default="2")
    parser.add_argument("--keep")
    args = parser.parse_args()
    antlr = os.environ.get("ANTLR_JAR", "/usr/local/share/antlr/antlr.jar")

    cases = sorted(BENCH.glob("*.spl"))
    if args.names:
        cases = [c for c in cases if any(c.stem.startswith(n) for n in args.names)]
    if args.keep:
        work = Path(args.keep)
        work.mkdir(parents=True, exist_ok=True)
        holder = None
    else:
        holder = tempfile.TemporaryDirectory(prefix="cs323-p6-bench-")
        work = Path(holder.name)

    speedups, speedups_min, failed = [], [], 0
    print(f"{'benchmark':<14}{'base ms':>10}{'ours ms':>10}{'S':>8}{'S(min)':>8}")
    for spl in cases:
        try:
            base, ours = build(spl, work, antlr)
            data = spl.with_suffix(".in").read_bytes()
            t_base, t_ours = [], []
            for i in range(args.rounds):
                order = [(base, t_base), (ours, t_ours)]
                if i % 2:
                    order.reverse()
                outputs = {}
                for exe, acc in order:
                    spent, out = timed(exe, data, args.core)
                    acc.append(spent)
                    outputs[exe] = out
                if outputs[base] != outputs[ours]:
                    raise RuntimeError(f"wrong output: expected {outputs[base][:80]!r}, "
                                       f"got {outputs[ours][:80]!r}")
            mean_base = sum(t_base) / len(t_base)
            mean_ours = sum(t_ours) / len(t_ours)
            s = mean_base / mean_ours
            s_min = min(t_base) / min(t_ours)
            speedups.append(s)
            speedups_min.append(s_min)
            print(f"{spl.stem:<14}{mean_base * 1000:>10.1f}{mean_ours * 1000:>10.1f}{s:>8.3f}{s_min:>8.3f}")
        except (RuntimeError, subprocess.TimeoutExpired) as error:
            failed += 1
            print(f"{spl.stem:<14} FAIL {error}")
    if speedups:
        geo = math.exp(sum(math.log(s) for s in speedups) / len(speedups))
        geo_min = math.exp(sum(math.log(s) for s in speedups_min) / len(speedups_min))
        print(f"{'geomean':<14}{'':>20}{geo:>8.3f}{geo_min:>8.3f}   worst {min(speedups):.3f}   failed {failed}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
