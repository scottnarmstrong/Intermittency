#!/usr/bin/env python3
"""Check the axioms of the main theorems (standard library only; run `lake build` first).

For each paper, `release.json` names the modules and the theorems which correspond to the numbered results of the paper, and each
`comparator.json` names the theorems of a Solution. Lean is asked for their axioms with `#print axioms`. Every theorem must be
reported, with no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
RELEASE = json.loads(Path(__file__).with_name("release.json").read_text(encoding="utf-8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(label: str, modules: list[str], names: list[str]) -> bool:
    """Ask Lean for the axioms of `names`, in one process which imports `modules`."""
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Probe.lean"
        file.write_text("".join(f"import {m}\n" for m in modules) + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", str(file)], cwd=LEAN, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = {m[1]: {a.strip() for a in m[2].split(",") if a.strip()}
             for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", out)}
    found.update({m[1]: set() for m in re.finditer(r"'(\S+)' does not depend on any axioms", out)})
    good = run.returncode == 0 and bool(names)
    for name in names:
        passed = name in found and found[name] <= ALLOWED
        good &= passed
        print("ok  " if passed else "FAIL", label, name, sorted(found[name]) if name in found else "not reported", flush=True)
    if run.returncode:
        print(out)
    return good


def main() -> int:
    good = True
    for paper, data in RELEASE["theorems"].items():
        good &= check(paper, data["modules"], data["names"])
    for config in sorted(LEAN.glob("*Challenges/*/comparator.json")):
        info = json.loads(config.read_text(encoding="utf-8"))
        good &= check(config.parent.name, [info["solution_module"]], info["theorem_names"])
    print("check-axioms:", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
