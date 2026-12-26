#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Freedom Included / Daniel Joseph Barnhart Clark
# SPDX-License-Identifier: GPL-3.0-or-later
# Advisory Schema v11 oracle. Python stays the schema validator.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
formal="$root/formal"
cd "$formal"

shopt -s globstar
if grep -nE '\bsorry\b|debug\.skipKernelTC' -- **/*.lean; then
  echo "formal-oracle: sorry or debug.skipKernelTC is present" >&2
  exit 1
else
  status=$?
  if [[ $status != 1 ]]; then
    exit "$status"
  fi
fi

lake build
axioms=$(lake env lean Axioms.lean)
printf '%s\n' "$axioms"
python3 - "$axioms" <<'PY'
import re
import sys

allowed = {"propext", "Quot.sound", "Classical.choice"}
expected = {
    "Tendcf.Oracle.checkWritersOverlapFree_sound",
    "Tendcf.Oracle.checkPeerProjection_sound",
}
seen = set()
line_format = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)
for line in sys.argv[1].splitlines():
    match = line_format.fullmatch(line)
    if match is None:
        sys.exit(f"formal-oracle: unexpected axiom report line: {line}")
    theorem, axioms = match.groups()
    if theorem not in expected or theorem in seen:
        sys.exit(f"formal-oracle: unexpected or repeated axiom report for {theorem}")
    seen.add(theorem)
    names = {name.strip() for name in axioms.split(",")} if axioms else set()
    if extra := names - allowed:
        sys.exit(f"formal-oracle: {theorem} has axioms outside the standard set: {sorted(extra)}")
if missing := expected - seen:
    sys.exit(f"formal-oracle: missing axiom report for {sorted(missing)}")
PY

work=$(mktemp -d "$formal/.lake/oracle.XXXXXX")
trap 'rm -rf "$work"' EXIT

python3 - "$root" "$work" <<'PY'
import copy
import json
import pathlib
import sys

import yaml


root, work = map(pathlib.Path, sys.argv[1:])


def write(name, doc):
    (work / f"{name}.json").write_text(json.dumps(doc))


def duplicate(name, doc, key, first_key_literal, first_value):
    # Insert a shadowed member before its valid counterpart. Keep the text raw
    # so the oracle sees both occurrences, including differently escaped keys.
    text = json.dumps(doc, ensure_ascii=False)
    member = json.dumps(key, ensure_ascii=False) + ": "
    assert member in text
    duplicate_member = f"{first_key_literal}: {json.dumps(first_value)}, {member}"
    (work / f"{name}.json").write_text(text.replace(member, duplicate_member, 1))


writer_sources = {
    "writers-positive": "examples/launchd-writers.yml",
    "writers-nested": "examples/broken/04-nested-writer-prefix/launchd-writers.yml",
    "writers-exact": "examples/broken/239-launchd-writers-exact-label-overlap-prefix/launchd-writers.yml",
}
for name, path in writer_sources.items():
    write(name, yaml.safe_load((root / path).read_text()))
table = yaml.safe_load((root / writer_sources["writers-positive"]).read_text())
write("writers-bad-key", {**table, "writers": [{"label": 4, "writer": "cfengine"}]})
duplicate("writers-duplicate-top", table, "writers", '"writers"', [])
duplicate("writers-duplicate-nested", table, "prefix", r'"pr\u0065fix"', "ignored.*")

goal = json.loads((root / "deploy/darwin/canary/goal-file.json").read_text())
goal_overlap = copy.deepcopy(goal)
goal_overlap["domains"]["supervision"]["entries"]["unit-writer"]["com.tendcf.canary.main"] = {
    "state": "present", "writer": "cfengine"
}
write("goal-overlap", goal_overlap)
write("goal-no-supervision", {**goal, "domains": {"device-trust": goal["domains"]["device-trust"]}})
write("goal-no-entries", {**goal, "domains": {"supervision": {"coverage": "deliberately-unmanaged"}}})
write("goal-no-writers", {**goal, "domains": {"supervision": {"entries": {}}}})
write("goal-bad-domains", {**goal, "domains": []})
write("goal-bad-supervision", {**goal, "domains": {"supervision": "bad"}})
write("goal-bad-entries", {**goal, "domains": {"supervision": {"entries": None}}})
for kind, value in [("array", []), ("string", "bad"), ("null", None),
                    ("entry", {"com.example.svc": []}),
                    ("writer", {"com.example.svc": {"state": "present", "writer": 4}})]:
    write(f"goal-bad-unit-writer-{kind}", {
        **goal, "domains": {"supervision": {"entries": {"unit-writer": value}}}
    })
write("goal-wrong-version", {**goal, "schema_version": 12})
duplicate("goal-duplicate-top", goal, "domains", '"domains"', {})
duplicate("goal-duplicate-nested", goal, "com.tendcf.canary.*", '"com.tendcf.canary.*"', None)

fixtures = root / "formal/fixtures"
main = json.loads((fixtures / "peer-mac-main.json").read_text())
backup = json.loads((fixtures / "peer-vps-backup.json").read_text())
hosts = json.loads((fixtures / "peer-vps-backup-and-hosts.json").read_text())
label, = hosts["rendered"]
write("peer-reordered", {**main, "rendered": main["rendered"][::-1]})
write("peer-extra-label", {**hosts, "rendered": [label, "com.example.extra"]})
write("peer-repeated-label", {**hosts, "rendered": [label, label]})
collision = copy.deepcopy(hosts)
selected = next(service for service in collision["services"] if service["launchd"]["label"] == label)
also_selected = {**selected, "name": "also-selected"}
del also_selected["role"]
collision["services"].append(also_selected)
collision["rendered"].append(label)
write("peer-colliding-declarations", collision)
write("peer-law1-extra-backup", {**backup, "rendered": [label]})
write("peer-law2-missing-explicit-host", {**hosts, "rendered": []})
write("peer-law3-missing-diagnostic", {**hosts, "diagnostics": []})
bad_hosts = copy.deepcopy(hosts)
bad_hosts["services"][0]["hosts"] = [True]
write("peer-malformed-hosts", bad_hosts)
write("peer-wrong-version", {**hosts, "goal_schema_version": 12})
duplicate("peer-duplicate-top", hosts, "rendered", '"rendered"', [])
duplicate("peer-duplicate-nested", hosts, "main", r'"ma\u0069n"', "shadowed")
# Also cover a key inside an array element and escape equality beyond ASCII.
nested = copy.deepcopy(hosts)
nested["services"][0]["env"] = {"🚀": "fixture-name"}
duplicate("peer-duplicate-surrogate", nested, "🚀", r'"\ud83d\ude80"', "shadowed")
PY

exe="$formal/.lake/build/bin/formal-oracle"

reject() {
  local reason=$1 status=0
  shift
  "$exe" "$@" >"$work/rejection.log" 2>&1 || status=$?
  if [[ $status != 1 ]] || ! grep -Fq -- "$reason" "$work/rejection.log"; then
    printf 'formal-oracle: expected exit 1 and %s for %s (got exit %s)\n' "$reason" "$*" "$status" >&2
    cat "$work/rejection.log" >&2
    exit 1
  fi
  printf 'rejected %s (%s)\n' "$*" "$reason"
}

"$exe" writers "$work/writers-positive.json" expect-clean
for case in writers-nested writers-exact; do
  reject 'overlap=true, expected false' writers "$work/$case.json" expect-clean
  "$exe" writers "$work/$case.json" expect-overlap
done
"$exe" goal "$root/deploy/darwin/canary/goal-file.json" expect-clean
reject 'writer overlap=true, expected false' goal "$work/goal-overlap.json" expect-clean
"$exe" goal "$work/goal-overlap.json" expect-overlap
for case in goal-no-supervision goal-no-entries goal-no-writers; do
  "$exe" goal "$work/$case.json" expect-clean
done

reject 'writer key: expected string' writers "$work/writers-bad-key.json" expect-clean
reject 'domains: expected object' goal "$work/goal-bad-domains.json" expect-clean
reject 'supervision: expected object' goal "$work/goal-bad-supervision.json" expect-clean
reject 'entries: expected object' goal "$work/goal-bad-entries.json" expect-clean
for shape in array string null; do
  reject 'unit-writer: expected object' goal "$work/goal-bad-unit-writer-$shape.json" expect-clean
done
reject 'unit-writer.com.example.svc: expected object' goal "$work/goal-bad-unit-writer-entry.json" expect-clean
reject 'unit-writer.com.example.svc.writer: expected string' goal "$work/goal-bad-unit-writer-writer.json" expect-clean
reject 'schema_version is 12, expected 11' goal "$work/goal-wrong-version.json" expect-clean

# Law 1 skips the backup without hosts. Law 2 renders the explicitly listed
# backup. Both fixtures carry the same Law 3 diagnostic saying "not rendered".
"$exe" peer "$formal/fixtures/peer-mac-main.json"
"$exe" peer "$formal/fixtures/peer-vps-backup.json"
"$exe" peer "$formal/fixtures/peer-vps-backup-and-hosts.json"
"$exe" peer "$work/peer-reordered.json"
for case in extra-label repeated-label colliding-declarations law1-extra-backup law2-missing-explicit-host; do
  reject 'rendered label projection mismatch' peer "$work/peer-$case.json"
done
reject 'missing backup/peer diagnostic' peer "$work/peer-law3-missing-diagnostic.json"
reject 'list item: expected string' peer "$work/peer-malformed-hosts.json"
reject 'goal_schema_version is 12, expected 11' peer "$work/peer-wrong-version.json"

# All three CLI inputs must reject raw duplicates before JSON object construction.
for position in top nested; do
  reject 'duplicate JSON object key' writers "$work/writers-duplicate-$position.json" expect-clean
  reject 'duplicate JSON object key' goal "$work/goal-duplicate-$position.json" expect-clean
  reject 'duplicate JSON object key' peer "$work/peer-duplicate-$position.json"
done
reject 'duplicate JSON object key' peer "$work/peer-duplicate-surrogate.json"
