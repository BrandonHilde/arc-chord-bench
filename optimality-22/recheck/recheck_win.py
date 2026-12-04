"""Independent re-implementation of the global search in the claimed optimality proof for
n unit circles in a circle (555tery/quandle-orbit-series#113); n = 21 or 22.

Written from the mathematics; shares no code with the author's archive.  Differences on purpose:
radial grid 300 (theirs 256/1024), angle unit 1e-9 rad (theirs 1e-8/1e-16), cosine bounds from
mpmath interval arithmetic (theirs: Taylor polynomials), pi from hard-coded digits (theirs: Machin).

Setting.  Centres of 21 unit circles in a circle of radius R = b + 1 are 21 points in the disk of
radius b with pairwise distances >= 2.  Put q = b - 4/b.  Every point at distance >= q from the
origin can be pushed out to distance exactly b without breaking any distance (projection lemma).
After that there are m "outer" points on the circle of radius b and k = 21 - m "inner" points at
distance < q.  Sort the inner points by angle; c[g] = number of outer points between inner point g
and inner point g+1.  For fixed distances r_i of the inner points, "can the angles be chosen?" is a
system of difference constraints  theta_j - theta_i >= w_ij, feasible iff it has no positive cycle.
The search splits the box of possible (r_1..r_k) and discards a sub-box when a positive cycle
exists for lower bounds w_ij valid on the whole sub-box.

usage:  recheck21.py tables                       build and save the tables
        recheck21.py run M [budget]               all classes with M outer points
        recheck21.py selftest configs.json        follow real packings down the tree (must survive)
"""
import sys, math, json, time
from fractions import Fraction as Fr
import numpy as np
from numba import njit, prange

U = 10 ** 9                                   # angle unit: 1e-9 rad
PI_LO = Fr(314159265358979323846, 10 ** 20)   # pi = 3.14159265358979323846264...
PI_HI = PI_LO + Fr(1, 10 ** 20)
PI_LO_U = math.floor(PI_LO * U)
TAU_UP = math.ceil(2 * PI_HI * U)
# R_j - 1 for j = 1..14 circles (proved optimal: Pirl 1969 for j <= 10, Melissen 1994 for 11,
# Fodor 2000/2003 for 12 and 13, Ekanayake-LaFountain 2024 for 14), rounded DOWN to 4 places.
LOWR = [None, "0", "1", "1.1547", "1.4142", "1.7013", "2", "2", "2.3047", "2.6131", "2.8130",
        "2.9238", "3.0296", "3.2360", "3.3284"]
_closed = {3: 2 / math.sqrt(3), 4: math.sqrt(2), 5: math.sqrt(2 * (1 + 1 / math.sqrt(5))), 8: 1 / math.sin(math.pi / 7),
           9: math.sqrt(2 * (2 + math.sqrt(2))), 11: 1 / math.sin(math.pi / 9), 13: 1 + math.sqrt(5)}
for _j, _v in _closed.items():
    assert 0 <= _v - float(LOWR[_j]) < 1e-4, (_j, _v)


def cos_lower(a):
    """exact rational lower bound for cos(a / U), from interval arithmetic"""
    from mpmath import iv
    from mpmath.libmp import to_rational
    iv.dps = 40
    p, q = to_rational(iv.cos(iv.mpf(a) / U)._mpi_[0])
    return Fr(int(p), int(q))


def acos_lb(c):
    """an integer a with 0 <= a/U <= acos(c)   (c an exact Fraction; clipped to [-1, 1])"""
    if c >= 1: return 0
    if c <= -1: return PI_LO_U
    a = min(PI_LO_U, max(0, int(math.acos(float(c)) * U) - 2))
    while a > 0 and cos_lower(a) < c: a -= 1          # cos(a/U) >= c  and  a/U <= pi  =>  a/U <= acos(c)
    return a


class Setup:
    def __init__(self, B, N):
        self.B = B = Fr(B); self.N = N; self.Q = Q = B - 4 / B
        assert B > 2 and Q > 0 and Q * Q <= B * B - 4       # H is nondecreasing on [0, Q]
        r = [Q * i / N for i in range(N + 1)]
        H = np.zeros(N + 1, np.int64); D = np.zeros((N + 1, N + 1), np.int64)
        for i, x in enumerate(r):
            # H: least angle between a point at distance x and a point at distance B, 2 apart
            if x > 0 and B - x < 2: H[i] = acos_lb((B * B + x * x - 4) / (2 * B * x))
            for j in range(i, N + 1):
                y = r[j]
                # D: least angle between points at distances x and y that are >= 2 apart
                if x + y < 2: v = PI_LO_U                  # no angle works; pi is the continuous extension
                elif x == 0 or y == 0 or abs(x - y) >= 2: v = 0
                else: v = acos_lb((x * x + y * y - 4) / (2 * x * y))
                D[i, j] = D[j, i] = v
        self.H, self.D = H, D
        self.alpha = acos_lb(1 - 2 / (B * B))              # least angle between two outer points
        self.P2 = math.ceil(2 * N / Q)                     # index >= P2  =>  distance >= 2
        self.PF = math.floor(2 * N / Q)                    # index sum must be >= 2N/Q
        assert Fr(self.P2) * Q / N >= 2
        self.RG = np.array([0] + [math.ceil(Fr(v) * N / Q) for v in LOWR[1:]], np.int64)
        self.MOM = np.array([math.ceil(Fr(j * (j - 1), 2) * N * N / (Q * Q)) for j in range(23)], np.int64)

    def save(self, fn):
        np.savez_compressed(fn, H=self.H, D=self.D, alpha=self.alpha, P2=self.P2, PF=self.PF, RG=self.RG, MOM=self.MOM,
                            B=str(self.B), N=self.N)

    @staticmethod
    def load(fn):
        z = np.load(fn); s = Setup.__new__(Setup)
        s.H, s.D, s.RG, s.MOM = z["H"], z["D"], z["RG"], z["MOM"]
        s.alpha, s.P2, s.PF, s.N = int(z["alpha"]), int(z["P2"]), int(z["PF"]), int(z["N"])
        s.B = Fr(str(z["B"])); s.Q = s.B - 4 / s.B
        return s


def classes(m, k):
    """one representative of every arrangement of m outer points in k cyclic gaps, up to rotation and reflection"""
    out = []
    def rec(prefix, left, slots):
        if slots == 1:
            c = prefix + (left,); rev = c[::-1]
            best = min([c[i:] + c[:i] for i in range(k)] + [rev[i:] + rev[:i] for i in range(k)])
            if best == c: out.append(c)
            return
        for v in range(left + 1): rec(prefix + (v,), left - v, slots - 1)
    rec((), m, k)
    return np.array(out, np.int64)


@njit(cache=True)
def corner_min(D, a, b, c, d):
    v = D[a, c]
    if D[a, d] < v: v = D[a, d]
    if D[b, c] < v: v = D[b, c]
    if D[b, d] < v: v = D[b, d]
    return v


@njit(cache=True)
def weights(c, m, lo, hi, H, D, alpha, tau, W):
    """lower bounds W[i,j] <= theta_j - theta_i, for lifted angles theta_0 <= ... <= theta_{k-1} <= theta_0 + 2 pi"""
    k = len(c)
    for i in range(k):
        if m >= 1 and 2 * H[lo[i]] + (m - 1) * alpha > tau: return False     # all m outer points fit in one turn
        cnt = 0
        for s in range(1, k):
            j = i + s
            if j >= k: j -= k
            g = j - 1
            if g < 0: g += k
            cnt += c[g]                                    # outer points met going forward from i to j
            d = corner_min(D, lo[i], hi[i], lo[j], hi[j])
            if cnt > 0:
                e = H[lo[i]] + H[lo[j]] + (cnt - 1) * alpha
                if e > d: d = e
            W[i, j] = d if j > i else d - tau
        W[i, i] = 0
    return True


@njit(cache=True)
def closure(W):
    """max-plus closure; False if there is a positive cycle"""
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


@njit(cache=True)
def radial_ok(hi, P2, RG, MOM):
    u = np.sort(hi); s = 0
    for j in range(len(u)):
        if j + 1 < len(RG) and u[j] < RG[j + 1]: return False   # the (j+1) innermost points need radius R_{j+1} - 1
        s += u[j] * u[j]
        if s < MOM[j + 1]: return False                          # sum of squared distances of j+1 points >= j(j+1)/2
    if len(u) >= 2 and u[0] + u[1] < P2: return False
    return True


@njit(cache=True)
def slice_bad(i, a, b, lo, hi, H, D, ub, hub, P2, G):
    """True if no feasible configuration has r_i in grid slice [a, b] (other variables anywhere in the box)"""
    if H[a] > hub[i]: return True
    for j in range(len(lo)):
        if j == i: continue
        if G[b] + G[hi[j]] < P2: return True
        if corner_min(D, a, b, lo[j], hi[j]) > ub[i, j]: return True
    return False


@njit(cache=True)
def in_box(tg, lo, hi):
    for i in range(len(tg)):
        if tg[i] < lo[i] - 1e-9 or tg[i] > hi[i] + 1e-9: return False
    return True


@njit(cache=True)
def search(c, H, D, alpha, tau, P2, PF, RG, MOM, budget, leaves, tg, track, lo0, hi0, G, origin):
    """returns (status, nodes, nleaves, maxdepth).  status 0: every box discarded (class impossible);
    1: undecided boxes of width one grid step remain (stored in leaves); 2: budget ran out.
    With track=True only the branch containing the real configuration tg is followed, and status 9 means
    that the search discarded a box containing it (which would be a bug)."""
    k = len(c); N = len(H) - 1; m = 0
    for g in range(k): m += c[g]
    if m * alpha > tau: return 0, 0, 0, 0
    depthcap = k * 24 + 8
    slo = np.zeros((depthcap, k), np.int64); shi = np.zeros((depthcap, k), np.int64)
    slo[0, :] = lo0; shi[0, :] = hi0; top = 1; nodes = 0; nleaves = 0; maxdepth = 1
    W = np.zeros((k, k), np.int64); ub = np.zeros((k, k), np.int64); hub = np.zeros(k, np.int64)
    t = tg.copy()
    while top > 0:
        if nodes >= budget: return 2, nodes, nleaves, maxdepth
        top -= 1; lo = slo[top].copy(); hi = shi[top].copy(); nodes += 1
        dead = False
        for rep in range(41):                               # the last pass only tests; it never cuts
            for i in range(k):                              # r_i + r_j >= 2   (G: position of a grid point on the full grid)
                for j in range(k):
                    if i != j and PF - G[hi[j]] > G[lo[i]]:
                        lo[i] += PF - G[hi[j]] - G[lo[i]]          # grid points inside one window are consecutive
                        if lo[i] > hi[i]: dead = True; break
                if dead: break
            if dead: break
            for i in range(k):
                if lo[i] > hi[i]: dead = True
            if dead: break
            for i in range(k):                              # one point may be moved to the origin if all others are >= 2 away
                if hi[i] == 0 or not origin: continue
                good = True
                for j in range(k):
                    if j != i and G[lo[j]] < P2: good = False
                if good:
                    lo[i] = 0; hi[i] = 0; t[i] = 0.0
                    break
            if not radial_ok(G[hi], P2, RG, MOM): dead = True; break
            if not weights(c, m, lo, hi, H, D, alpha, tau, W): dead = True; break
            if not closure(W): dead = True; break
            # upper bounds that follow from the closed lower bounds
            for i in range(k):
                hub[i] = (tau - (m - 1) * alpha) // 2 if m >= 1 else tau
            for i in range(k):
                cnt = 0
                for s in range(1, k):
                    j = i + s
                    if j >= k: j -= k
                    g = j - 1
                    if g < 0: g += k
                    cnt += c[g]
                    fwd_up = -W[j, i] if j > i else tau - W[j, i]          # forward angle from i to j is at most this
                    back_up = (tau - W[i, j]) if j > i else -W[i, j]       # the other way round is at most this
                    ub[i, j] = fwd_up if fwd_up < back_up else back_up     # angle between i and j is at most this
                    if cnt > 0:
                        hb = fwd_up - (cnt - 1) * alpha
                        if hb - H[lo[j]] < hub[i]: hub[i] = hb - H[lo[j]]
                        if hb - H[lo[i]] < hub[j]: hub[j] = hb - H[lo[i]]
            changed = False
            if rep == 40: break
            for i in range(k):
                if hi[i] - lo[i] < 2: continue
                a = lo[i]; b = hi[i]
                if slice_bad(i, a, b, lo, hi, H, D, ub, hub, P2, G): dead = True; break
                if slice_bad(i, a, a + 1, lo, hi, H, D, ub, hub, P2, G):       # cut from below
                    l = a + 1; r = b
                    while r - l > 1:
                        mid = (l + r) // 2
                        if slice_bad(i, a, mid, lo, hi, H, D, ub, hub, P2, G): l = mid
                        else: r = mid
                    lo[i] = l; changed = True
                a = lo[i]
                if b - a >= 2 and slice_bad(i, b - 1, b, lo, hi, H, D, ub, hub, P2, G):   # cut from above
                    l = a; r = b - 1
                    while r - l > 1:
                        mid = (l + r) // 2
                        if slice_bad(i, mid, b, lo, hi, H, D, ub, hub, P2, G): r = mid
                        else: l = mid
                    hi[i] = r; changed = True
            if dead or not changed: break
        if track and (dead or not in_box(t, lo, hi)): return 9, nodes, nleaves, maxdepth
        if dead: continue
        w = 0; iw = 0
        for i in range(k):
            if hi[i] - lo[i] > w: w = hi[i] - lo[i]; iw = i
        if w <= 1:
            if track: return 1, nodes, 1, maxdepth
            if nleaves < len(leaves): leaves[nleaves, 0] = lo; leaves[nleaves, 1] = hi
            nleaves += 1
            continue
        mid = (lo[iw] + hi[iw]) // 2
        if track:
            slo[top] = lo; shi[top] = hi
            if t[iw] <= mid: shi[top, iw] = mid
            else: slo[top, iw] = mid
            top += 1
        else:
            if top + 2 > depthcap: return 2, nodes, nleaves, maxdepth
            slo[top] = lo; shi[top] = hi; shi[top, iw] = mid; top += 1
            slo[top] = lo; shi[top] = hi; slo[top, iw] = mid; top += 1
            if top > maxdepth: maxdepth = top
    return (1 if nleaves else 0), nodes, nleaves, maxdepth


@njit(parallel=True, cache=True)
def run_classes(cs, H, D, alpha, tau, P2, PF, RG, MOM, budget):
    out = np.zeros((len(cs), 4), np.int64)
    for n in prange(len(cs)):
        leaves = np.zeros((1, 2, cs.shape[1]), np.int64); tg = np.zeros(cs.shape[1])
        kk = cs.shape[1]; NN = len(H) - 1
        s, nodes, nl, md = search(cs[n], H, D, alpha, tau, P2, PF, RG, MOM, budget, leaves, tg, False, np.zeros(kk, np.int64), np.full(kk, NN, np.int64), np.arange(NN + 1), True)
        out[n, 0] = s; out[n, 1] = nodes; out[n, 2] = nl; out[n, 3] = md
    return out


def get_setup(B, N):
    fn = f"tables_{B}_{N}.npz"
    try: return Setup.load(fn)
    except FileNotFoundError:
        t = time.time(); s = Setup(B, N); s.save(fn); print(f"tables for B={B}, N={N} built in {time.time() - t:.0f} s", flush=True)
        return s


def main():
    cmd = sys.argv[1]
    if cmd == "tables":
        get_setup(sys.argv[2], int(sys.argv[3]))
    elif cmd == "run":
        B, N, n, m = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); budget = int(sys.argv[6]) if len(sys.argv) > 6 else 2000
        s = get_setup(B, N); k = n - m; cs = classes(m, k); t = time.time()
        args = (s.H, s.D, s.alpha, TAU_UP, s.P2, s.PF, s.RG, s.MOM)
        out = np.full((len(cs), 4), 2, np.int64); out[:, 1] = 0
        while True:
            todo = np.flatnonzero(out[:, 0] == 2)
            if not len(todo) or budget > 20_000_000: break
            res = run_classes(cs[todo], *args, budget)
            nodes_before = out[todo, 1]; out[todo] = res; out[todo, 1] += nodes_before
            print(f"  {m}+{k}: budget {budget}: undecided-by-budget {int((out[:, 0] == 2).sum())}, with leaves {int((out[:, 0] == 1).sum())}, "
                  f"excluded {int((out[:, 0] == 0).sum())} of {len(cs)}  ({time.time() - t:.0f} s)", flush=True)
            budget *= 20
        np.savez_compressed(f"result_{B}_{N}_{m}_{k}.npz", classes=cs, out=out)
        print(f"RESULT {m}+{k}: classes {len(cs)}, excluded {int((out[:, 0] == 0).sum())}, with leaves {int((out[:, 0] == 1).sum())}, "
              f"out of budget {int((out[:, 0] == 2).sum())}, nodes {int(out[:, 1].sum())}, max stack {int(out[:, 3].max())}, {time.time() - t:.0f} s", flush=True)
    elif cmd == "selftest":
        B, N, cfg = sys.argv[2], int(sys.argv[3]), sys.argv[4]
        s = get_setup(B, N); Bf, Qf = float(s.B), float(s.Q); data = json.load(open(cfg)); assert data["b"] <= Bf
        args = (s.H, s.D, s.alpha, TAU_UP, s.P2, s.PF, s.RG, s.MOM); stat = {}; prof = {}
        for cfgi in data["configs"]:
            P = np.array(cfgi["p"]); r = np.hypot(P[:, 0], P[:, 1]); th = np.arctan2(P[:, 1], P[:, 0])
            outer = r >= Qf; order = [int(i) for i in np.argsort(th)]; inner = [i for i in order if not outer[i]]; k = len(inner)
            if k < 2: continue
            pos = {i: n for n, i in enumerate(order)}
            c = np.array([(pos[inner[(a + 1) % k]] - pos[inner[a]]) % len(order) - 1 for a in range(k)], np.int64)
            assert c.sum() == outer.sum()
            tg = r[inner] * N / Qf; leaves = np.zeros((1, 2, k), np.int64)
            st = search(c, *args, 10 ** 9, leaves, tg, True, np.zeros(k, np.int64), np.full(k, N, np.int64), np.arange(N + 1), True)[0]
            stat[int(st)] = stat.get(int(st), 0) + 1; key = (int(outer.sum()), k); prof[key] = prof.get(key, 0) + 1
        print(f"selftest B={B} N={N}: profiles {dict(sorted(prof.items()))}; outcomes {stat}  (1 = survived, 9 = wrongly discarded)")


if __name__ == "__main__":
    main()
