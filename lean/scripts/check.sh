#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if [[ ${1-} == --test ]]; then
  test -s RegistryChallenge.lean
  test -s RegistrySolution.lean
  test -s comparator.json
  test "$(grep -c '^#print axioms ' PrintAxioms.lean)" = 5
  exit 0
fi

lake build RegistrySolution
report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
import json
import re
import sys
from pathlib import Path


def check(report):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    targets = json.loads(Path("comparator.json").read_text())["theorem_names"]
    findings = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report))
    if len(targets) != 5 or set(findings) != set(targets):
        raise SystemExit("Incomplete axiom report")
    for name, result in findings.items():
        extra = {axiom.strip() for axiom in result.split(",") if axiom.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms in {name}: {sorted(extra)}")


if __name__ == "__main__":
    check(sys.argv[1])
PY

lake --no-cache comparator --config=comparator.json
