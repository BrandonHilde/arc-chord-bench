"""Build an exact certificate for a saved packing: every inner product between circle centres, written
exactly in terms of x = (R - 1)^2.

Usage:  python certify.py packings/17_seed2026.json [digits] [cache file]

The packing file must already hold its polynomial (run identify.py first). If P is that polynomial
and P' its derivative, each inner product g is stored as the polynomial h with g = h(x) / P'(x);
written this way the numbers in h stay small.

This step uses decimals (to many digits) to GUESS the exact expressions. Nothing here is trusted:
verify.py then checks the certificate with whole numbers and fractions only.
"""
import itertools
import json
import os
import pickle
import sys
import time
from fractions import Fraction
from math import gcd

import flint
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

import packlib

path = sys.argv[1]
digits = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
cache = sys.argv[3] if len(sys.argv) > 3 else None
state = packlib.load(path)
n = state["n"]
poly = [int(c) for c in state["polynomial_in_x"]]
degree = len(poly) - 1
use = digits * 3 // 4
t0 = time.time()

if cache and os.path.exists(cache):
    x_text, targets, reduced = pickle.load(open(cache, "rb"))
    mp.mp.dps = digits + 30
    x = mp.mpf(x_text)
else:
    R, centre, left = packlib.sharpen(state, digits)
    mp.mp.dps = digits + 30
    x = (R - 1) ** 2
    slope = sum(k * poly[k] * x ** (k - 1) for k in range(1, degree + 1))
    fixed = [i for i in range(n) if i not in state["loose"]]
    targets = {f"{i},{j}": mp.nstr((centre[i][0] * centre[j][0] + centre[i][1] * centre[j][1]) * slope, digits + 20)
               for i, j in itertools.combinations_with_replacement(fixed, 2)}
    # reduce the lattice of powers of x once; each inner product then needs only a short step
    scale = mp.mpf(10) ** use
    rows = [[int(j == i) for j in range(degree)] + [0, int(mp.nint(scale * x ** i))] for i in range(degree)]
    reduced = [[int(t) for t in row] for row in flint.fmpz_mat(rows).lll().tolist()]
    x_text = mp.nstr(x, digits + 20)
    if cache:
        pickle.dump((x_text, targets, reduced), open(cache, "wb"))
print(f"prepared {len(targets)} inner products in {time.time() - t0:.0f}s", flush=True)
scale = mp.mpf(10) ** use
powers = [x ** k for k in range(degree)]

# Closest-vector step (Babai rounding). With the reduced rows B, solve (B B^T) w = (last column of B)
# once, exactly. For a target h, the whole-number combination of rows nearest to it is then
# round(H * w), where H is h scaled up. One short multiplication per inner product.
B = flint.fmpz_mat([row[:degree] + [row[-1]] for row in reduced])
w = (B * B.transpose()).solve(flint.fmpz_mat([[row[-1]] for row in reduced]))
weights = [(int(w[i, 0].p), int(w[i, 0].q)) for i in range(degree)]
unimodular = [row[:degree] for row in reduced]
denominators = [1]                                # denominators that have worked; their common multiple is tried first


def express(text):
    h = mp.mpf(text)
    if abs(h) < mp.mpf(10) ** (-(digits - 100)):          # an inner product that is exactly zero
        return ["0"] * degree
    common = 1
    for D in denominators:
        common = common * D // gcd(common, D)
    candidates = [1, common] + [common * m for m in range(2, 60)] + list(range(2, 2000))
    for D in candidates:
        H = int(mp.nint(scale * h * D))
        y = [(2 * H * p + q) // (2 * q) for p, q in weights]
        a = [sum(y[i] * unimodular[i][k] for i in range(degree)) for k in range(degree)]
        terms = [ak * pk for ak, pk in zip(a, powers)]
        total = abs(sum(terms) - h * D)
        largest = max(max(abs(t) for t in terms), abs(h * D))
        if total == 0 or mp.log10(largest / total) > use + (digits - use) / 2:
            if D not in denominators:
                denominators.append(D)
            return [str(Fraction(ak, D)) for ak in a]
    return None


gram = {}
for done, (key, text) in enumerate(targets.items(), start=1):
    gram[key] = express(text)
    if gram[key] is None:
        raise SystemExit(f"inner product {key} could not be written in terms of x at {digits} digits")
    if done in (1, 5) or done % 20 == 0:
        print(f"   {done}/{len(targets)} written exactly, {time.time() - t0:.0f}s", flush=True)
print("denominators used:", sorted(denominators))
width = 10 ** (8 * degree + 40)                     # the root is pinned down to one part in this
fixed = [i for i in range(n) if i not in state["loose"]]

# Loose circles are not pinned by contacts. Move each to where it has the most room, then record its
# centre as (fraction) * centre a + (fraction) * centre b for two fixed centres a and b.
R50, centre50, _ = packlib.sharpen(state, 50)
mp.mp.dps = digits + 30                             # sharpen() lowered the working precision
pos = {i: (float(centre50[i][0]), float(centre50[i][1])) for i in fixed}
a_ref = state["anchor"]
b_ref = max((i for i in fixed if i != a_ref), key=lambda i: abs(pos[a_ref][0] * pos[i][1] - pos[a_ref][1] * pos[i][0]))
loose_at = {}
for k in state["loose"]:
    def room(p):
        gaps = [float(R50) - 1 - np.hypot(*p)] + [np.hypot(p[0] - q[0], p[1] - q[1]) - 2 for q in pos.values()]
        return -min(gaps)
    best = minimize(room, [state["x"][k], state["y"][k]], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-12})
    p = best.x
    det = pos[a_ref][0] * pos[b_ref][1] - pos[a_ref][1] * pos[b_ref][0]
    alpha = (p[0] * pos[b_ref][1] - p[1] * pos[b_ref][0]) / det
    beta = (pos[a_ref][0] * p[1] - pos[a_ref][1] * p[0]) / det
    loose_at[str(k)] = [str(Fraction(round(alpha * 10 ** 6), 10 ** 6)), str(Fraction(round(beta * 10 ** 6), 10 ** 6))]
    pos[k] = (float(p[0]), float(p[1]))
    print(f"   loose circle {k}: room to spare {-best.fun:.4f}")
cert = {"n": n, "circles": fixed, "loose": loose_at, "basis": [a_ref, b_ref],
        "polynomial_constant_term_first": [str(c) for c in poly],
        "root_between": [f"{int(mp.floor(x * width))}/{width}", f"{int(mp.floor(x * width)) + 1}/{width}"],
        "wall": [i for i in state["wall"] if i in fixed],
        "touch": [t for t in state["touch"] if t[0] in fixed and t[1] in fixed],
        "inner_products_times_derivative": gram}
out = f"proofs/{n}.json"
json.dump(cert, open(out, "w"), indent=0)
print(f"wrote {out}: {len(gram)} inner products, polynomial of degree {degree}, {time.time() - t0:.0f}s")
