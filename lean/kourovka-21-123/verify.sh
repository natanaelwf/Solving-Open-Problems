#!/usr/bin/env bash
# Build the project, print the statements, replay the proofs and run the numerical checks.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -rnwE "sorry|admit|axiom|native_decide|unsafe|partial[[:space:]]+(def|instance)|implemented_by|run_tac|run_elab" Flow21123 Flow21123.lean; then
  echo "Forbidden keyword found." >&2; exit 1
fi
lake build Flow21123
echo "== Statements"
lake env lean Statements.lean
echo "== Kernel replay and axioms"
lake env lean --run Replay.lean
echo "== Numerical checks"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 verify_examples.py
echo "All verification steps passed."
