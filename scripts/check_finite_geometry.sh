#!/bin/bash
set -euo pipefail
repo_root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo_root/lean/DiscreteGeometry"
log_dir="$(mktemp -d)"
trap 'rm -rf "$log_dir"' EXIT
lake build FiniteGeometry
if rg -n '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque) ' FiniteGeometry FiniteGeometry.lean; then
    echo 'Forbidden proof placeholder or declaration found.'
    exit 1
fi
lake env lean FiniteGeometryAxioms.lean | tee "$log_dir/axioms.log"
python3 "$repo_root/scripts/check_axioms.py" FiniteGeometryAxioms.lean "$log_dir/axioms.log"
