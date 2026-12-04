#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mathlib="${MATHLIB_DIR:-$root/.deps/mathlib}"
lean_bin="${LEAN_BIN:-$(dirname -- "$(command -v lean)")}"
expected_mathlib=0df444a360eaa60ab8c11dca51a86af692955474
expected_lean=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
export PATH="$lean_bin:$PATH"
temp="$(mktemp -d)"
trap 'rm -rf -- "$temp"' EXIT
export LEAN_PATH="$temp"
cd -- "$mathlib"
test "$(git rev-parse HEAD)" = "$expected_mathlib"
lean_version="$(lake env lean --version)"
[[ "$lean_version" == *"$expected_lean"* ]]
printf '%s\nMathlib commit %s\n' "$lean_version" "$expected_mathlib"
for module in ReversibleRule GrowthBounds OrbitBridge StageEngine StageFlights ActualOrbit WitnessFacts; do
  lake env lean --root="$root" -o "$temp/$module.olean" "$root/$module.lean"
done
