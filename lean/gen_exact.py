"""Turn a packing certificate (proofs/N.json) into a Lean file that proves, with Lean's kernel doing
the arithmetic, that N unit circles fit in a circle of radius exactly 1 + sqrt(x0), where x0 is a
root of the certificate's polynomial.

Usage:  python lean/gen_exact.py proofs/17.json lean/CirclePacking

This writes lean/CirclePacking/Exact17.lean. The script first repeats in Python every check the Lean
file will ask the kernel to do, by the same procedure, so a file is only written if its checks are
going to pass.

How the centres are described. The certificate gives every inner product of two centres as h / P'(x0)
with h a polynomial. Take the two basis centres a and b from the certificate and put
    a_i = D * h_ia,   t_i = a_a * (D * h_ib) - a_i * a_b,   E = D * P' * a_a,   F = t_b,
with D a whole number clearing the denominators. Then centre i is the point
    ( a_i / sqrt(E),  t_i / sqrt(E * F) )
(first coordinate along centre a, second across it). The Lean statement only needs these formulas
to satisfy the packing conditions, which is what is checked: exactly (as polynomial identities) for
circles that touch, and with fractions that bracket each quantity for circles that do not.
"""
import json
import os
import sys
from fractions import Fraction
from math import lcm

cert = json.load(open(sys.argv[1]))
out = sys.argv[2]
n = cert["n"]

# ---------- the same arithmetic as lean/CirclePacking/Basic.lean ----------


def padd(p, q):
    m = min(len(p), len(q))
    return [p[k] + q[k] for k in range(m)] + (p[m:] if len(p) > m else q[m:])


def psub(p, q):
    return padd(p, [-c for c in q])


def pmul(p, q):
    if not p or not q:
        return []
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def evZ(l, b):
    total = 0
    for c in reversed(l):
        total = c + b * total
    return total


def l1(l):
    return sum(abs(c) for c in l)


def unpack(b, fuel, z):
    digits = []
    for _ in range(fuel):
        dgt = (z + b // 2) % b - b // 2
        digits.append(dgt)
        z = (z - dgt) // b
    return digits


def vanishes(b, fuel, P, value, norm):
    """value and norm are the expression's value at b and its size bound."""
    pb = evZ(P, b)
    q = unpack(b, fuel, value // pb)
    return value == evZ(q, b) * pb and norm + l1(q) * l1(P) < b


def ivq(lo, hi, l):
    A = B = Fraction(0)
    for c in reversed(l):
        A, B = c + min(lo * A, hi * A), c + max(lo * B, hi * B)
    return A, B


def diff(p, q):
    return p[0] - q[1], p[1] - q[0]


def sq_low(b):
    return b[0] * b[0] if b[0] > 0 else b[1] * b[1] if b[1] < 0 else Fraction(0)


def sq_high(b):
    return max(b[0] * b[0], b[1] * b[1])


# ---------- the certificate ----------
P = [int(c) for c in cert["polynomial_constant_term_first"]]
d = len(P) - 1
a, b = cert["basis"]
loose = {int(k): [Fraction(t) for t in ab] for k, ab in cert["loose"].items()}
order = sorted(list(cert["circles"]) + list(loose))
assert order == list(range(n)), order
wall_set = set(cert["wall"])
touch_set = {tuple(sorted(t)) for t in cert["touch"]}


def h_raw(i, j):
    key = f"{i},{j}" if f"{i},{j}" in cert["inner_products_times_derivative"] else f"{j},{i}"
    fr = [Fraction(s) for s in cert["inner_products_times_derivative"][key]]
    return fr + [Fraction(0)] * (d - len(fr))


def h(i, j):
    """h for the pair (i, j) with j one of the two basis centres; loose circles are combinations."""
    if i in loose:
        al, be = loose[i]
        return [al * u + be * v for u, v in zip(h_raw(a, j), h_raw(b, j))]
    return h_raw(i, j)


ha = {i: h(i, a) for i in range(n)}
hb = {i: h(i, b) for i in range(n)}
D = 1
for i in range(n):
    for f in ha[i] + hb[i]:
        D = lcm(D, f.denominator)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


A = {i: trim(int(f * D) for f in ha[i]) for i in range(n)}
Hb = {i: [int(f * D) for f in hb[i]] for i in range(n)}
T = {i: trim(psub(pmul(A[a], Hb[i]), pmul(A[i], A[b]))) for i in range(n)}
dP = [k * P[k] for k in range(1, d + 1)]
E = trim(pmul([D * c for c in dP], A[a]))
F = T[b]

# ---------- exact checks: circles that touch ----------
FUEL = 4 * d + 4


def wall_value_norm(i, B):
    ai, ti, e, f = evZ(A[i], B), evZ(T[i], B), evZ(E, B), evZ(F, B)
    value = B * (e * f) - (ai * ai * f + ti * ti)
    norm = 1 * (l1(E) * l1(F)) + (l1(A[i]) ** 2 * l1(F) + l1(T[i]) ** 2)
    return value, norm


def sep_value_norm(i, j, B):
    da, dt = evZ(A[i], B) - evZ(A[j], B), evZ(T[i], B) - evZ(T[j], B)
    e, f = evZ(E, B), evZ(F, B)
    value = da * da * f + dt * dt - 4 * (e * f)
    norm = (l1(A[i]) + l1(A[j])) ** 2 * l1(F) + (l1(T[i]) + l1(T[j])) ** 2 + 4 * (l1(E) * l1(F))
    return value, norm


exact_wall = sorted(wall_set)
exact_sep = sorted(touch_set)
power = 50
while True:
    B = 10 ** power
    if all(vanishes(B, FUEL, P, *wall_value_norm(i, B)) for i in exact_wall) and \
            all(vanishes(B, FUEL, P, *sep_value_norm(i, j, B)) for i, j in exact_sep):
        break
    power += 50
    if power > 20000:
        sys.exit(f"n = {n}: an exact check does not pass; the certificate's contacts are not exact")

# ---------- bracketing checks: everything else ----------
lo_c, hi_c = (Fraction(s) for s in cert["root_between"])
SIG = 30


def outward(fr, up):
    """Round to SIG significant digits, down or up."""
    if fr == 0:
        return Fraction(0)
    size = len(str(abs(fr.numerator))) - len(str(fr.denominator))        # about log10 |fr|
    scale = Fraction(10) ** (SIG - size)
    scaled = fr * scale
    whole = -((-scaled.numerator) // scaled.denominator) if up else scaled.numerator // scaled.denominator
    return Fraction(whole) / scale


def bracket(l, lo, hi):
    lo_v, hi_v = ivq(lo, hi, l)
    return outward(lo_v, False), outward(hi_v, True)


digits = 20
while True:
    M = 10 ** digits
    lo = Fraction((lo_c.numerator * M) // lo_c.denominator, M)
    hi = lo + Fraction(1, M)
    s_lo, s_hi = ivq(lo, lo, P), ivq(hi, hi, P)
    good = lo > 0 and ((s_lo[1] < 0 < s_hi[0]) or (s_hi[1] < 0 < s_lo[0]))
    if good:
        bA = {i: bracket(A[i], lo, hi) for i in range(n)}
        bT = {i: bracket(T[i], lo, hi) for i in range(n)}
        bE, bF = bracket(E, lo, hi), bracket(F, lo, hi)
        good = bE[0] > 0 and bF[0] > 0
    if good:
        for i in range(n):
            if i not in wall_set and not sq_high(bA[i]) * bF[1] + sq_high(bT[i]) <= lo * bE[0] * bF[0]:
                good = False
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) not in touch_set and not 4 * bE[1] * bF[1] <= \
                        sq_low(diff(bA[i], bA[j])) * bF[0] + sq_low(diff(bT[i], bT[j])):
                    good = False
    if good:
        break
    digits += 20
    if M > lo_c.denominator:
        sys.exit(f"n = {n}: the checks do not pass even at the full precision of the certificate")
pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
print(f"n = {n}: degree {d}; {len(exact_wall) + len(exact_sep)} exact checks (base 10^{power}), "
      f"{n - len(exact_wall) + len(pairs) - len(exact_sep)} bracketing checks (interval width 10^-{digits}); "
      f"all pass in the Python mirror")

# ---------- write the Lean file ----------
name = f"Exact{n}"
ns = f"CirclePacking.{name}"


def lst(p):
    return "[" + ", ".join(str(c) for c in p) + "]"


def rat(fr):
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator} / {fr.denominator}"


def pair(bk):
    return f"({rat(bk[0])}, {rat(bk[1])})"


def poly_text(co):
    """c_d * x^d + ... + c_0 as Lean source."""
    terms = []
    for k in range(len(co) - 1, -1, -1):
        c = co[k]
        if c == 0:
            continue
        mag = abs(c)
        body = str(mag) if k == 0 else f"{mag} * x" if k == 1 else f"{mag} * x ^ {k}"
        terms.append((" - " if c < 0 else " + ") + body if terms else ("-" if c < 0 else "") + body)
    return "".join(terms)


shown = 12
lo_int = (lo.numerator * 10 ** shown) // lo.denominator
lo_txt = str(lo_int)[:-shown] + "." + str(lo_int)[-shown:]
hi_txt = str(lo_int + 1)[:-shown] + "." + str(lo_int + 1)[-shown:]
R_low = 1 + float(lo) ** 0.5

L = [f"""import CirclePacking.Basic

/-!
# {n} unit circles fit in a circle of radius exactly `1 + √x`, `x` a root of a degree-{d} polynomial

Generated by `lean/gen_exact.py` from `proofs/{n}.json`. The root is `x = {lo_txt}…`, so the outer
radius is `{R_low:.10f}…`, the radius of the best packing of {n} circles known.

`packable_{n}`, at the end, is the statement. Nothing here says that the packing is the best possible.
-/

namespace {ns}

/-- The minimal polynomial of `x`, constant term first. -/
def P : List ℤ := {lst(P)}
/-- The root lies between these two fractions. -/
def lo : ℚ := {rat(lo)}
def hi : ℚ := {rat(hi)}
/-- Base used for the exact checks. -/
def B : ℤ := {B}
def E : List ℤ := {lst(E)}
def F : List ℤ := {lst(F)}

/-! Two polynomials per circle; `packable_of_cert` says how they give the centre. -/
"""]
for i in range(n):
    L.append(f"def a{i} : List ℤ := {lst(A[i])}\ndef t{i} : List ℤ := {lst(T[i])}")
L.append("\ndef pts : List (List ℤ × List ℤ) := [" + ", ".join(f"(a{i}, t{i})" for i in range(n)) + "]")
L.append(f"""
/-- `x` is a root of `P` in the stated interval. -/
def Root (x : ℝ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) ∧ ev P x = 0

theorem lo_pos : 0 < lo := by decide +kernel

theorem root_exists : ∃ x : ℝ, Root x :=
  exists_root P lo hi (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! Fractions that bracket each quantity at the root. -/

def bE : ℚ × ℚ := {pair(bE)}
def bF : ℚ × ℚ := {pair(bF)}""")
for i in range(n):
    L.append(f"def ba{i} : ℚ × ℚ := {pair(bA[i])}\ndef bt{i} : ℚ × ℚ := {pair(bT[i])}")
L.append("")


def enc(label, poly, bk):
    return (f"theorem enc_{label} (x : ℝ) (hx : Root x) : Within (ev {poly} x) {bk} :=\n"
            f"  within_of_ivq lo hi x lo_pos.le hx.1 hx.2.1 {poly} {bk} (by decide +kernel)")


L.append(enc("E", "E", "bE"))
L.append(enc("F", "F", "bF"))
for i in range(n):
    L.append(enc(f"a{i}", f"a{i}", f"ba{i}"))
    L.append(enc(f"t{i}", f"t{i}", f"bt{i}"))
L.append("\n/-! Every circle is inside the outer circle (exactly on it for the wall circles). -/\n")
for i in range(n):
    head = f"theorem w_{i} (x : ℝ) (hx : Root x) : WallAt x E F (a{i}, t{i}) :=\n  "
    if i in wall_set:
        L.append(head + f"wallTouch_spec B {FUEL} hx.2.2 (by decide +kernel)")
    else:
        L.append(head + f"wallFar_spec hx.1 (enc_a{i} x hx) (enc_t{i} x hx) (enc_E x hx) (enc_F x hx) (by decide +kernel)")
L.append("\n/-! Every two circles are at least 2 apart (exactly 2 for the touching pairs). -/\n")
for i, j in pairs:
    head = f"theorem s_{i}_{j} (x : ℝ) (hx : Root x) : SepAt x E F (a{i}, t{i}) (a{j}, t{j}) :=\n  "
    if (i, j) in touch_set:
        L.append(head + f"sepTouch_spec B {FUEL} hx.2.2 (by decide +kernel)")
    else:
        L.append(head + f"sepFar_spec (enc_a{i} x hx) (enc_a{j} x hx) (enc_t{i} x hx) (enc_t{j} x hx)\n"
                        f"    (enc_E x hx) (enc_F x hx) (by decide +kernel)")


def chain(items):
    return "".join(f"(forall_cons {it} " for it in items) + "forall_nil" + ")" * len(items)


wall_chain = chain([f"(w_{i} x hx)" for i in range(n)])
sep_chain = "".join(f"(List.Pairwise.cons {chain([f'(s_{i}_{j} x hx)' for j in range(i + 1, n)])} " for i in range(n)) \
    + "List.Pairwise.nil" + ")" * n
L.append(f"""
theorem checks_wall (x : ℝ) (hx : Root x) : ∀ p ∈ pts, WallAt x E F p :=
  {wall_chain}

set_option maxRecDepth 10000 in
theorem checks_sep (x : ℝ) (hx : Root x) : pts.Pairwise (SepAt x E F) :=
  {sep_chain}

theorem packable_at_root (x : ℝ) (hx : Root x) : Packable (1 + √x) {n} := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast lo_pos) hx.1
  have h := packable_of_cert x E F pts hx0 (pos_of_within (enc_E x hx) (by decide +kernel))
    (pos_of_within (enc_F x hx) (by decide +kernel)) (checks_wall x hx) (checks_sep x hx)
  have hlen : pts.length = {n} := by decide
  rw [hlen] at h
  exact h

set_option maxRecDepth 10000 in
theorem ev_eq (x : ℝ) : ev P x =
    {poly_text(P)} := by
  simp only [ev, P]
  push_cast
  ring

/-- **{n} unit circles fit in a circle of radius exactly `1 + √x`**, where `x` is a root, between
`{lo_txt}` and `{hi_txt}`, of the polynomial shown. -/
theorem packable_{n} : ∃ x : ℝ, {lo_txt} < x ∧ x < {hi_txt} ∧
    {poly_text(P)} = 0 ∧
    Packable (1 + √x) {n} := by
  obtain ⟨x, hx⟩ := root_exists
  have h1 := hx.1
  have h2 := hx.2.1
  simp only [lo, hi] at h1 h2
  refine ⟨x, ?_, ?_, ?_, packable_at_root x hx⟩
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith
  · rw [← ev_eq]; exact hx.2.2

end {ns}
""")
path = os.path.join(out, name + ".lean")
with open(path, "w") as f:
    f.write("\n".join(L))
print(f"wrote {path} ({os.path.getsize(path) // 1024} KB)")
