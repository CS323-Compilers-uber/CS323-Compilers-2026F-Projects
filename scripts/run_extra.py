#!/usr/bin/env python3
"""Run testcases/project6/extra/*.in exactly like the OJ: java Main < case.in.

Each run is compared separately (one point per run, as in official scoring).
Usage: ANTLR_JAR=... python3 scripts/run_extra.py   (after make build)
"""
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from caseio import unpack_output  # noqa: E402

root = Path(__file__).resolve().parents[1]
jar = os.environ.get("ANTLR_JAR", "/usr/local/share/antlr/antlr.jar")
cmd = ["java", "-Xmx128m", "-cp", f"{root}/target/project.jar:{jar}", "Main"]
passed = total = 0
for case in sorted((root / "testcases/project6/extra/in").glob("*.in")):
    expected = unpack_output((root / "testcases/project6/extra/out" / f"{case.stem}.out").read_bytes())
    proc = subprocess.run(cmd, input=case.read_bytes(), capture_output=True, timeout=120, cwd=root)
    actual = unpack_output(proc.stdout) if proc.returncode == 0 else []
    ok = sum(a == e for a, e in zip(actual, expected)) if len(actual) == len(expected) else 0
    total += len(expected)
    passed += ok
    status = "PASS" if ok == len(expected) else "FAIL"
    detail = "" if ok == len(expected) else " :: " + proc.stderr.decode("utf-8", "replace")[:300].strip()
    print(f"[{status}] extra {case.stem}: {ok}/{len(expected)}{detail}")
    if ok < len(expected) and len(actual) == len(expected):
        for i, (a, e) in enumerate(zip(actual, expected), 1):
            if a != e:
                print(f"    run {i}: expected {e!r}, got {a!r}")
                break
print(f"Extra score: {passed}/{total}")
sys.exit(0 if passed == total else 1)
