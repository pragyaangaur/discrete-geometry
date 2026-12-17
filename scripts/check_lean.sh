#!/bin/bash
set -euo pipefail
command -v rg >/dev/null
command -v python3 >/dev/null
repo_root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo_root/lean/DiscreteGeometry"
log_dir="$(mktemp -d)"
trap 'rm -rf "$log_dir"' EXIT
if ! lake build >"$log_dir/build.log" 2>&1; then
  cat "$log_dir/build.log"
  exit 1
fi
tail -5 "$log_dir/build.log"
if rg -n '\b(sorry|admit)\b|^\s*(axiom|opaque) ' DiscreteGeometry DiscreteGeometry.lean; then
  echo 'Forbidden proof placeholder or declaration found.'
  exit 1
fi
if rg -n '\bnative_decide\b' DiscreteGeometry DiscreteGeometry.lean | grep -v '`native_decide`'; then
  echo 'native_decide requires investigation.'
  exit 1
fi
lake env lean Axioms.lean >"$log_dir/axioms.log" 2>&1
cat "$log_dir/axioms.log"
python3 "$repo_root/scripts/check_axioms.py" Axioms.lean "$log_dir/axioms.log"
