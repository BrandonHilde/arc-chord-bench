#!/bin/sh
# Checks the numbers of HIGHDIM.md with exact fractions, then attacks the Proposition on real surfaces (needs python with numpy).
cd "$(dirname "$0")" || exit 1; PYTHON=${PYTHON:-python3}
"$PYTHON" fractions_check.py || exit 1
bad=$(mktemp); for e in 1e-2 3e-4 1e-6; do ("$PYTHON" attack.py $e 120 50 || echo x >> "$bad") & done; wait
[ -s "$bad" ] && { echo "ATTACK SUCCEEDED: something is wrong"; exit 1; }; echo "all checks hold"
