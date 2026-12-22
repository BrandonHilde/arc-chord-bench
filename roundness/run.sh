#!/bin/sh
# Builds the checker and proves the bound $1 for all pairs of points.
#   sh run.sh                  the surface of PROOF.md, 1.51
#   sh run.sh 1.52 convex      the convex surface of CONVEX.md, and that it is convex
set -e
cd "$(dirname "$0")"; out=$(mktemp -d); flag=; [ "$2" = convex ] && flag=-DCONVEX; cc -O3 -ffp-contract=off $flag -o "$out/certify" certify.c -lm
"$out/certify" constants
[ -z "$flag" ] || "$out/certify" convex
for j in 0 1 2 3 4 5; do "$out/certify" "${1:-1.51}" $j 6 > "$out/$j" & done; wait
cat "$out"/[0-5]
if [ "$(grep -c ': PROVED' "$out"/[0-5] | grep -c ':1$')" = 6 ]; then echo "ALL PAIRS PROVED for ${1:-1.51}"; else echo "NOT PROVED"; exit 1; fi
