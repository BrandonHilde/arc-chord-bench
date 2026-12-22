#!/bin/sh
# Builds the checker and proves the bound given as $1 (default 1.51) for all pairs of points.
set -e
cd "$(dirname "$0")"; out=$(mktemp -d); cc -O3 -ffp-contract=off -o "$out/certify" certify.c -lm
"$out/certify" constants
for j in 0 1 2 3 4 5; do "$out/certify" "${1:-1.51}" $j 6 > "$out/$j" & done; wait
cat "$out"/[0-5]
if [ "$(grep -c ': PROVED' "$out"/[0-5] | grep -c ':1$')" = 6 ]; then echo "ALL PAIRS PROVED for ${1:-1.51}"; else echo "NOT PROVED"; exit 1; fi
