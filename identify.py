"""Look for the exact polynomial behind a saved packing's radius, and record it in the saved file.

Usage:  python identify.py packings/21_seed2026.json [digits] [degree degree ...]
The search is for a polynomial in x = (R - 1)^2; the degrees are tried in the order given.
"""
import sys
import time

import mpmath as mp

import packlib

path = sys.argv[1]
digits = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
degrees = [int(t) for t in sys.argv[3:]] or [8, 16, 32, 64]
state = packlib.load(path)
t0 = time.time()
R, centres, left = packlib.sharpen(state, digits)
mp.mp.dps = digits + 30
x = (R - 1) ** 2
found = packlib.find_polynomial(x, digits, degrees)
n = state["n"]
if found:
    co, cancel = found
    in_R = [f for f in packlib.in_terms_of_radius(co) if abs(mp.polyval(f[::-1], R)) < mp.mpf(10) ** (-digits // 2)]
    state["polynomial_in_x"] = [str(c) for c in co]
    state["degree_in_x"], state["degree_in_R"] = len(co) - 1, len(in_R[0]) - 1
    state["polynomial_digits"] = [digits, int(cancel)]
    packlib.save(state, path)
    big = max(len(str(abs(c))) for c in co)
    print(f"n={n}: degree {len(co) - 1} in x, degree {len(in_R[0]) - 1} in R, largest coefficient {big} digits, "
          f"cancels to {int(cancel)} of {digits} digits, {time.time() - t0:.0f}s", flush=True)
    if len(co) <= 9:
        print("   " + packlib.show(co, "x"))
else:
    print(f"n={n}: no polynomial of degree up to {max(degrees)} in x at {digits} digits, {time.time() - t0:.0f}s", flush=True)
