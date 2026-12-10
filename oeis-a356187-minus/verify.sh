#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd -- "${1:?Supply the built Mathlib checkout at the pinned commit}"

expected=0df444a360eaa60ab8c11dca51a86af692955474
actual=$(git rev-parse HEAD)
[[ "$actual" == "$expected" ]]
printf 'Mathlib %s\n' "$actual"
version=$(lake env lean --version)
printf '%s\n' "$version"
[[ "$version" == *'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'* ]]

lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
  lean "${flags[@]}" --root="$1" -o "$2/A356187Minus.olean" "$1/A356187Minus.lean"
  leanchecker --verbose A356187Minus
' _ "$root" "$build"
