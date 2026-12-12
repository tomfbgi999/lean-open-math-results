#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "${1:?Specify the pinned Mathlib working tree}"
rev=$(git rev-parse HEAD)
[[ $rev == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
printf "Mathlib %s\n" "$rev"
v=$(lake env lean --version)
printf '%s\n' "$v"
[[ $v == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  echo "Clean build with autoImplicit=false, relaxedAutoImplicit=false and warningAsError=true"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root="$1" -o "$2/Classification.olean" "$1/Classification.lean"
  leanchecker --verbose Classification
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root="$1" -o "$2/Extras.olean" "$1/Extras.lean"
  leanchecker --verbose Extras
  echo "leanchecker exit 0"
' _ "$root" "$out"
