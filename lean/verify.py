"""Build the selected Lake projects and check the reported axioms of the named results."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJECTS = json.loads((ROOT / "targets.json").read_text(encoding="utf-8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKS = {
    "dujella-1-7": ["Audit.lean", "Deps17.lean"],
    "dujella-3-10": ["Audit.lean"],
    "fermat-82": ["Auditoria.lean", "Conferencia.lean", "Testes.lean"],
    "hltv": ["Auditoria.lean", "Testes.lean"],
    "bounds": ["Auditoria113.lean", "Auditoria44.lean", "Teste.lean"],
}
INSTALLERS = {"dujella-1-7": "get_agbanwa.py", "bounds": "get_d1.py"}


def run(path, *cmd, capture=False):
    print("$", *cmd, flush=True)
    proc = subprocess.run(
        cmd,
        cwd=path,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
        encoding="utf-8",
    )
    if capture:
        print(proc.stdout, flush=True)
    proc.check_returncode()
    return proc.stdout


def check(output, targets):
    if "sorryAx" in output or "declaration uses " + chr(96) + "sorry" in output:
        raise ValueError("Admitted proof in axiom report")
    for name in targets:
        pattern = re.escape(f"'{name}' depends on axioms:") + r"\s*\[([^\]]*)\]"
        match = re.search(pattern, output)
        if not match:
            if f"'{name}' does not depend on any axioms" in output:
                continue
            raise ValueError(f"Missing axiom report for {name}")
        axioms = {s.strip() for s in match[1].split(",") if s.strip()}
        if extra := axioms - ALLOWED:
            raise ValueError(f"{name} uses {', '.join(sorted(extra))}")


def prepare(path):
    for row in (path / "CONTENTS.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        if hashlib.sha256((path / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed source: {path.name}/{name}")
    if path.name in INSTALLERS:
        run(path, sys.executable, INSTALLERS[path.name])


def verify(path, cache):
    name = path.name
    run(path, "lake", "env", "lean", "--version")
    if cache and name != "std":
        imports = (path / "imports.txt").read_text(encoding="utf-8").split()
        run(path, "lake", "exe", "cache", "get", *imports)
    run(path, "lake", "build")
    lean = ("lake", "env", "lean", "-j1", "-s65536")
    output = run(path, *lean, "ReleaseCheck.lean", capture=True)
    check(output, PROJECTS[name]["theorems"])
    options = ("-DwarningAsError=true",) if name == "dujella-1-7" else ()
    for file in CHECKS.get(name, ()):
        run(path, *lean, *options, file)
    for file in sorted(path.glob("verify_*.py")):
        run(path, sys.executable, file.name)


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to enable numerical checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=[*PROJECTS, "all"])
    parser.add_argument("--cache", action="store_true", help="Fetch cached Mathlib modules")
    parser.add_argument(
        "--prepare-only", action="store_true", help="Check files and restore external sources"
    )
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    for name in PROJECTS if args.project == "all" else [args.project]:
        print(f"\nProject {name}", flush=True)
        prepare(ROOT / name)
        if args.prepare_only:
            print("Prepared", name, flush=True)
        else:
            verify(ROOT / name, args.cache)
            print("PASS", name, flush=True)


if __name__ == "__main__":
    main()
