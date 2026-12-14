#!/usr/bin/env bash
# Build the common proof, then check both original problem statements.
# With --fresh, replay the resulting environment in a new Lean kernel.
set -euo pipefail
cd "$(dirname "$0")"
fresh=0
case "$#" in
  0) ;;
  1) if [[ "$1" != "--fresh" ]]; then echo 'usage: bash check.sh [--fresh]' >&2; exit 2; fi
     fresh=1 ;;
  *) echo 'usage: bash check.sh [--fresh]' >&2; exit 2 ;;
esac
lake --wfail build
scratch="$(mktemp -d "$PWD/.lake/wall-replay.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
cp ../OEIS-A011791/formal/Result.lean "$scratch/CaseFour.lean"
cp ../OEIS-A011792/formal/Result.lean "$scratch/CaseSix.lean"
printf 'import CaseFour\nimport CaseSix\n' > "$scratch/AllResults.lean"
for name in CaseFour CaseSix AllResults; do
  LEAN_PATH="$scratch" lake env lean -DwarningAsError=true \
    -R "$scratch" -o "$scratch/$name.olean" "$scratch/$name.lean"
done
if [[ "$fresh" = 1 ]]; then
  LEAN_PATH="$scratch" lake env leanchecker --fresh -v AllResults
  printf 'Fresh kernel replay passed.\n'
fi
