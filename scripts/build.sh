#!/bin/sh
# Check the complete development, then extract only the browser entry point.
set -eu
cd "$(dirname "$0")/.."
compiler=${AGDA:-agda}
"$compiler" --safe -i agda agda/Everything.agda
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"$compiler" --safe --js --js-es6 --no-main --compile-dir="$out" -i agda agda/Playground.agda
mkdir -p docs/generated
for previous in docs/generated/*.mjs; do
  if [ -f "$previous" ] && [ ! -f "$out/${previous##*/}" ]; then
    rm "$previous"
  fi
done
cp "$out"/*.mjs docs/generated/
