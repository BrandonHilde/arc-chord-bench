"""Second stage of the independent re-check: the seven surviving 13+8 classes.

Every box of inner distances that the coarse search (recheck21.py) could not discard is refined here
until it is either discarded (positive cycle in the angle constraints) or certified to lie inside the
ball of radius LOCAL_EPS around the nominal packing, where the exact local argument applies.

Formulation (different from the author's): all 20 non-central points are vertices of one constraint
graph, in angular order, with a lower bound on the angle between EVERY pair; no reduced arcs.
Angle unit 1e-12 rad; all bounds are exact rationals rounded in the safe direction.

usage: fine21.py leaves      (re-run the 7 classes at the coarse grid and store their terminal boxes)
       fine21.py refine      (refine those boxes)
"""
import sys, json, math, time
from fractions import Fraction as Fr
import numpy as np
from numba import njit
import recheck21 as rc

B_STR, N = "4.2523174751", 300
B = Fr(B_STR); BL = Fr("4.2523174750"); Q = B - 4 / B
U = 10 ** 12; T = 30; SCALE = N * 2 ** T          # fine radial index i  <->  distance Q * i / SCALE
PI_LO_U = math.floor(rc.PI_LO * U); TAU_UP = math.ceil(2 * rc.PI_HI * U)
LOCAL_EPS = Fr(1, 10 ** 5)
CERT = "../their-archive/upper_certificate.json"    # rational coordinates of the best-known packing (data only)


def cos_bounds(a):
    """exact rational lower and upper bounds for cos(a / U)"""
    from mpmath import iv
    from mpmath.libmp import to_rational
    iv.dps = 50
    lo, hi = iv.cos(iv.mpf(a) / U)._mpi_
    return Fr(*map(int, to_rational(lo))), Fr(*map(int, to_rational(hi)))


def sin_bounds(a):
    from mpmath import iv
    from mpmath.libmp import to_rational
    iv.dps = 50
    lo, hi = iv.sin(iv.mpf(a) / U)._mpi_
    return Fr(*map(int, to_rational(lo))), Fr(*map(int, to_rational(hi)))


def acos_lb(c):
    if c >= 1: return 0
    if c <= -1: return PI_LO_U
    a = min(PI_LO_U, max(0, int(math.acos(float(c)) * U) - 2000))
    while a > 0 and cos_bounds(a)[0] < c: a -= 1000
    a = max(a, 0)
    step = 1 << 20
    while step:                                    # push a up as far as the certified test allows
        if a + step <= PI_LO_U and cos_bounds(a + step)[0] >= c: a += step
        else: step >>= 1
    return a


_h, _d = {}, {}
def Hf(i):
    v = _h.get(i)
    if v is None:
        x = Q * i / SCALE
        v = _h[i] = acos_lb((B * B + x * x - 4) / (2 * B * x)) if (x > 0 and B - x < 2) else 0
    return v


def Df(i, j):
    if i > j: i, j = j, i
    v = _d.get((i, j))
    if v is None:
        x, y = Q * i / SCALE, Q * j / SCALE
        if x + y < 2: v = PI_LO_U
        elif x == 0 or y == 0 or abs(x - y) >= 2: v = 0
        else: v = acos_lb((x * x + y * y - 4) / (2 * x * y))
        _d[(i, j)] = v
    return v


ALPHA = acos_lb(1 - 2 / (B * B))


@njit(cache=True)
def closure(W):
    k = len(W)
    for s in range(k):
        for i in range(k):
            a = W[i, s]
            for j in range(k):
                v = a + W[s, j]
                if v > W[i, j]: W[i, j] = v
        for i in range(k):
            if W[i, i] > 0: return False
    return True


def nominal():
    """nominal packing in the frame used by the local certificate: outer point 7 at angle 0.
    Returns the 20 non-central points in angular order starting at inner point 5 (the one before the
    single gap), as (kind, nominal_x, nominal_y), and the nominal b."""
    z = json.load(open(CERT)); Dn = z["denominator"]; p = [(Fr(x, Dn), Fr(y, Dn)) for x, y in z["coordinates"]]
    order = [5, 19, 6, 7, 8, 0, 9, 10, 1, 11, 12, 2, 13, 14, 3, 15, 16, 4, 17, 18]
    ang = [math.atan2(float(p[i][1]), float(p[i][0])) % (2 * math.pi) for i in order]
    start = ang[0]; rel = [(a - start) % (2 * math.pi) for a in ang]
    assert all(rel[i] < rel[i + 1] for i in range(19)), "nominal points are not in the assumed angular order"
    return order, p, p[7][0]


def leaves_cmd():
    s = rc.get_setup(B_STR, N); args = (s.H, s.D, s.alpha, rc.TAU_UP, s.P2, s.PF, s.RG, s.MOM)
    z = np.load(f"result_{B_STR}_{N}_13_8.npz"); cs = z["classes"][z["out"][:, 0] == 1]; assert len(cs) == 7
    boxes = []
    for c in cs:
        leaves = np.zeros((400000, 2, 8), np.int64)
        st, nodes, nl, md = rc.search(c, *args, 10 ** 9, leaves, np.zeros(8), False)
        assert st == 1 and nl <= len(leaves)
        for lo, hi in leaves[:nl]:
            zero = np.flatnonzero(hi == 0); assert len(zero) == 1, "terminal box without a centre moved to the origin"
            j = int(zero[0]); g = list(c); g[j - 1] += g[j]; del g[j]
            lo = list(np.delete(lo, j)); hi = list(np.delete(hi, j))
            assert sorted(g) == [1, 2, 2, 2, 2, 2, 2], g
            v = g.index(1); g = g[v:] + g[:v]; lo = lo[v:] + lo[:v]; hi = hi[v:] + hi[:v]   # rotation only
            assert min(lo) >= s.P2                                     # all seven are >= 2 from the centre
            boxes.append((tuple(int(x) for x in lo), tuple(int(x) for x in hi)))
        print("class", list(c), "nodes", nodes, "terminal boxes", nl, flush=True)
    uniq = sorted(set(boxes)); json.dump(uniq, open("leaves_13_8.json", "w"))
    print("terminal boxes", len(boxes), "distinct after dropping the centre and rotating", len(uniq))


def refine_cmd():
    order, p, bnom = nominal()
    kind = [0 if i < 7 else 1 for i in order]                 # 0 inner, 1 outer, in angular order
    inner_pos = [n for n, i in enumerate(order) if i < 7]     # vertex index of the 7 inner points (box order)
    assert [order[n] for n in inner_pos] == [5, 6, 0, 1, 2, 3, 4]
    ref = order.index(7)                                       # the vertex placed at angle 0
    boxes = [(tuple(x * 2 ** T for x in lo), tuple(x * 2 ** T for x in hi)) for lo, hi in json.load(open("leaves_13_8.json"))]
    stack = boxes[:]; nodes = excluded = inside = 0; worst = Fr(0); t0 = time.time(); W = np.zeros((20, 20), np.int64)
    while stack:
        lo, hi = stack.pop(); nodes += 1
        h = [Hf(x) for x in lo]
        for u in range(20):
            for v in range(u + 1, 20):
                if kind[u] and kind[v]: d = ALPHA
                elif kind[u] != kind[v]:
                    d = h[inner_pos.index(u if not kind[u] else v)]
                else:
                    a, b = inner_pos.index(u), inner_pos.index(v)
                    d = min(Df(lo[a], lo[b]), Df(lo[a], hi[b]), Df(hi[a], lo[b]), Df(hi[a], hi[b]))
                W[u, v] = d; W[v, u] = d - TAU_UP
            W[u, u] = 0
        if not closure(W): excluded += 1; continue
        # certified enclosure of every coordinate used by the local certificate
        err = max(abs(BL - bnom), abs(B - bnom)); ok = True
        for v in range(20):
            lab = order[v]
            if lab in (7, 19): continue                        # 7 is (b, 0); 19 is the loose outer circle
            tl, th = int(W[ref, v]), -int(W[v, ref])          # angle of v minus angle of point 7, in units 1/U
            if tl > th: ok = False; break
            if kind[v]: rl, rh = BL, B
            else:
                a = inner_pos.index(v); rl, rh = Q * lo[a] / SCALE, Q * hi[a] / SCALE
            tm = (tl + th) // 2; dt = Fr(max(th - tm, tm - tl), U); rm = (rl + rh) / 2; dr = (rh - rl) / 2
            for (cl, ch), nomv in ((cos_bounds(tm), p[lab][0]), (sin_bounds(tm), p[lab][1])):
                e = max(abs(rm * cl - nomv), abs(rm * ch - nomv)) + dr + rm * dt    # |r f(t) - nominal|
                if e > err: err = e
        if ok and err < LOCAL_EPS:
            inside += 1; worst = max(worst, err); continue
        i = max(range(7), key=lambda j: hi[j] - lo[j])
        if hi[i] - lo[i] <= 1: raise SystemExit("FAILED: an undecided box reached the finest grid")
        mid = (lo[i] + hi[i]) // 2; l = list(lo); u_ = list(hi); u_[i] = mid; l[i] = mid
        stack.append((lo, tuple(u_))); stack.append((tuple(l), hi))
        if nodes % 20000 == 0: print(f"  nodes {nodes} stack {len(stack)} excluded {excluded} inside {inside} ({time.time() - t0:.0f} s)", flush=True)
    print(f"RESULT fine stage: start boxes {len(boxes)}, nodes {nodes}, discarded {excluded}, certified inside the local ball {inside}, "
          f"left over 0; largest coordinate error {float(worst):.3e} < {float(LOCAL_EPS)}; {time.time() - t0:.0f} s")


if __name__ == "__main__":
    {"leaves": leaves_cmd, "refine": refine_cmd}[sys.argv[1]]()
