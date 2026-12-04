#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mathlib_dir="${MATHLIB_DIR:-$source_dir/.deps/mathlib}"
lean_bin="${LEAN_BIN:-$(dirname -- "$(command -v lean)")}"
expected_mathlib=0df444a360eaa60ab8c11dca51a86af692955474
expected_lean=819816b2e0a3bf405af45ae5c7af2491d8f5bee6

export PATH="$lean_bin:$PATH"
output_dir="$(mktemp -d)"
trap 'rm -rf -- "$output_dir"' EXIT
export LEAN_PATH="$output_dir"

cd -- "$mathlib_dir"
test "$(git rev-parse HEAD)" = "$expected_mathlib"
lean_version="$(lake env lean --version)"
[[ "$lean_version" == *"$expected_lean"* ]]
printf '%s\nMathlib commit %s\n' "$lean_version" "$expected_mathlib"

for module in ArgumentObstruction IsothermalProfile TorusSections; do
  lake env lean --root="$source_dir" -o "$output_dir/$module.olean" "$source_dir/$module.lean"
done
