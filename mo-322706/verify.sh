#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd -- "${1:?Supply the pinned Mathlib checkout}"
commit=$(git rev-parse HEAD)
[[ "$commit" == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
printf 'Mathlib %s\n' "$commit"
version=$(lake env lean --version)
printf '%s\n' "$version"
[[ "$version" == *'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'* ]]
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  for module in AbsoluteCartesian RegisteredAtTypeUniverse UniverseDiagnostic PinnedTarget; do
    source=$1
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      --root="$source" -o "$2/$module.olean" "$source/$module.lean"
    leanchecker --verbose "$module"
  done
' _ "$root" "$build"
