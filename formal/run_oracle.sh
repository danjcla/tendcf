#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Freedom Included / Daniel Joseph Barnhart Clark
# SPDX-License-Identifier: GPL-3.0-or-later
# Advisory Schema v11 oracle. Python stays the schema validator.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
formal="$root/formal"
cd "$formal"

if grep -R --include='*.lean' -nE '\bsorry\b|debug\.skipKernelTC' "$formal"; then
  echo "formal-oracle: sorry or debug.skipKernelTC is present" >&2
  exit 1
fi

lake build
axioms=$(lake env lean Axioms.lean | tr '\n' ' ')
printf '%s\n' "$axioms"
if printf '%s\n' "$axioms" | grep -E "sorryAx|declaration uses 'sorry'"; then
  echo "formal-oracle: sorryAx is present" >&2
  exit 1
fi
python3 - "$axioms" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Quot.sound", "Classical.choice"}
found = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
plain = text.count("does not depend on any axioms")
if not found and not plain:
    sys.stderr.write("formal-oracle: no axiom report\n")
    raise SystemExit(1)
for group in found:
    names = {part.strip() for part in group.split(",") if part.strip()}
    extra = names - allowed
    if extra:
        sys.stderr.write(f"formal-oracle: axiom outside the standard set: {sorted(extra)}\n")
        raise SystemExit(1)
PY

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

python3 - "$root" "$work" <<'PY'
import json, pathlib, sys
try:
    import yaml
except ImportError:
    sys.stderr.write("PyYAML is required to read launchd writer tables\n")
    raise SystemExit(2)
root = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])

def dump_writers(src: pathlib.Path, dest: pathlib.Path) -> None:
    doc = yaml.safe_load(src.read_text())
    dest.write_text(json.dumps(doc))

dump_writers(root / "examples" / "launchd-writers.yml", work / "writers-positive.json")
dump_writers(root / "examples" / "broken" / "04-nested-writer-prefix" / "launchd-writers.yml", work / "writers-nested.json")
dump_writers(root / "examples" / "broken" / "239-launchd-writers-exact-label-overlap-prefix" / "launchd-writers.yml", work / "writers-exact.json")
PY

exe="$formal/.lake/build/bin/formal-oracle"
"$exe" writers "$work/writers-positive.json" expect-clean
"$exe" writers "$work/writers-nested.json" expect-overlap
"$exe" writers "$work/writers-exact.json" expect-overlap
"$exe" goal "$root/deploy/darwin/canary/goal-file.json" expect-clean

# Negative goal artifacts: the canary file with one overlapping writer claim.
python3 - "$root" "$work" <<'PY'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])
goal = json.loads((root / "deploy/darwin/canary/goal-file.json").read_text())
writers = goal["domains"]["supervision"]["entries"]["unit-writer"]
writers["com.tendcf.canary.main"] = {"state": "present", "writer": "cfengine"}
(work / "goal-overlap.json").write_text(json.dumps(goal))
PY
if "$exe" goal "$work/goal-overlap.json" expect-clean; then
  echo "formal-oracle: overlapping goal writer was accepted" >&2
  exit 1
fi
"$exe" goal "$work/goal-overlap.json" expect-overlap

for case in "$formal/fixtures"/peer-*.json; do
  "$exe" peer "$case"
done
