#!/usr/bin/env python3
"""Check the Lean sources (standard library only; no build is needed).

* No `sorry`, `sorryAx`, `admit`, `stop`, `axiom`, `native_decide`, `maxHeartbeats`, `debug.skipKernelTC`, `implemented_by`,
  `unsafe` or `#exit` in code. Comments and strings are ignored. The exemption is one `sorry` for each theorem of a
  `Challenge.lean`, where the theorems are stated without their proofs.
* Each `Challenge.lean` imports only Mathlib. Each `comparator.json` names its Challenge and Solution, permits only the three
  standard axioms, and names theorems which both files declare. No file imports a Challenge.
* The libraries import only each other, Mathlib and the four other dependencies, and there are no symbolic links.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
RELEASE = json.loads(Path(__file__).with_name("release.json").read_text(encoding="utf-8"))
OUTSIDE = {"Mathlib", "Homogenization", "MarkovProcess", "Algsuperdiff",
           "EllipticRegularity", "PDEFoundation", "DGNMStatements", "HoleFillingStatements"}
FORBIDDEN = re.compile(
    r"(?<![\w.'])(sorry|sorryAx|admit|axiom|native_decide|maxHeartbeats|synthInstance\.maxHeartbeats|debug\.skipKernelTC|implemented_by|unsafe)"
    r"(?![\w'])|#exit\b|(?m:^[ \t]*stop[ \t]*$)")
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def code_only(text: str) -> str:
    """The text with comments and strings removed."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif text[i] == "r" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'.")) and (m := RAW.match(text, i)):
            j = text.find('"' + m[1], m.end())
            i = n if j < 0 else j + 1 + len(m[1])
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif text[i] == "'" and (m := CHAR.match(text, i)) and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            i = m.end()
            out.append(" ")
        else:
            j = i + 1
            while j < n and text[j] not in "-/r\"'":
                j += 1
            out.append(text[i:j])
            i = j
    return "".join(out)


def main() -> int:
    errors, files = [], []
    libraries = set(RELEASE["libraries"])
    for path in sorted(LEAN.rglob("*")):
        if ".lake" in path.relative_to(LEAN).parts:
            continue
        if path.is_symlink():
            errors.append(f"{path.relative_to(LEAN)}: symbolic link")
        elif path.suffix == ".lean" and path.name != "lakefile.lean":
            files.append(path)
    configs = {}
    for path in sorted(LEAN.glob("*Challenges/*/comparator.json")):
        configs[path.parent.relative_to(LEAN).as_posix()] = json.loads(path.read_text(encoding="utf-8"))
    if {name.split("/")[1] for name in configs} != set(RELEASE["comparators"]):
        errors.append("scripts/release.json does not list the comparators of the libraries")
    code = {}
    for path in files:
        name = path.relative_to(LEAN).as_posix()
        code[name] = text = code_only(path.read_text(encoding="utf-8"))
        if name.split("/")[0].removesuffix(".lean") not in libraries:
            errors.append(f"{name}: not in a library of scripts/release.json")
        folder, _, last = name.rpartition("/")
        stated = len(configs[folder]["theorem_names"]) if last == "Challenge.lean" and folder in configs else 0
        hits = [m[0] for m in FORBIDDEN.finditer(text)]
        if hits != ["sorry"] * stated:
            errors.append(f"{name}: found {hits}, allowed are {stated} sorry")
        for module in IMPORT.findall(text):
            top = module.split(".")[0]
            if module.endswith(".Challenge") or top not in libraries | OUTSIDE or (last == "Challenge.lean" and top != "Mathlib"):
                errors.append(f"{name}: imports {module}")
    for folder, info in configs.items():
        library, key = folder.split("/")
        module = f"{library}.{key if key.isalnum() else '«' + key + '»'}"
        if (info["challenge_module"], info["solution_module"]) != (f"{module}.Challenge", f"{module}.Solution"):
            errors.append(f"{folder}: unexpected module names")
        if set(info["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
            errors.append(f"{folder}: unexpected permitted axioms")
        if not info["theorem_names"]:
            errors.append(f"{folder}: no theorem named")
        for full in info["theorem_names"]:
            for role in ("Challenge", "Solution"):
                if not re.search(rf"(?m)^(?:public )?theorem (?:\S+\.)?{re.escape(full.split('.')[-1])}(?![\w'.])", code[f"{folder}/{role}.lean"]):
                    errors.append(f"{folder}/{role}.lean does not declare {full}")
    for error in errors:
        print("FAIL", error)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} files, {len(configs)} comparators)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
