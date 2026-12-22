#!/bin/sh
# Checks the Lemma of HIGHDIM.md with interval arithmetic, then attacks the Proposition on real surfaces (needs python with numpy).
cd "$(dirname "$0")" || exit 1; out=$(mktemp -d); cc -O3 -ffp-contract=off -o "$out/h" highdim.c -lm || exit 1; bad=0
for j in 0 1 2 3 4 5; do "$out/h" $j 6 || bad=1; done
[ $bad = 0 ] && echo "LEMMA PROVED" || { echo "LEMMA NOT PROVED"; exit 1; }
for e in 1e-2 3e-4 1e-6; do ${PYTHON:-python3} attack.py $e 60 40 || exit 1; done
