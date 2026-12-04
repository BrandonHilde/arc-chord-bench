"""Refinement stage of the independent re-check for 22 circles.

For a class that the coarse search (grid N) could not discard, take the bounding box ("hull") of its
undecided boxes, lay a grid F times finer over that hull only, and search again.  Repeat.  Every
feasible configuration of the class lies in some undecided box, hence in the hull, so nothing is lost.
The fine grid exists only inside the hull: its points are the fine grid points of the nine coordinate
windows, sorted by radius.  The radial rules use each point's position on the full fine grid; moving a centre to the origin is not used.

usage: refine22.py B N n m class_index levels [split]     (split: treat r_1 < r_2 and r_1 > r_2 separately)"""
import sys, math, time, json
from fractions import Fraction as Fr
import numpy as np
import recheck_win as rc

F = 16
def acos_lb_bis(c):
    """largest integer a (found by bisection) with a/U <= pi and a certified cos(a/U) >= c"""
    if c >= 1: return 0
    if c <= -1: return rc.PI_LO_U
    lo, hi = 0, rc.PI_LO_U                      # cos_lower(lo) >= c holds at lo = 0
    if rc.cos_lower(hi) >= c: return hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if rc.cos_lower(mid) >= c: lo = mid
        else: hi = mid
    return lo
def window_tables(B, Ng, lo, hi):
    """tables on the union of the windows [lo_i, hi_i] of the grid with Ng steps.
    Angles are lower bounds in units of 1e-9 rad.  Entries whose cosine is within 1e-9 of +-1 are computed
    exactly; the others in double precision minus a margin of 3e-9 rad (the rounding error there is below
    1e-10), and a random sample of them is verified exactly."""
    Bq = Fr(B); Q = Bq - 4 / Bq
    pts = sorted(set(j for a, b in zip(lo, hi) for j in range(int(a), int(b) + 1)))
    pos = {j: v for v, j in enumerate(pts)}; P = len(pts)
    r = np.array([float(Q * j / Ng) for j in pts]); Bf = float(Bq)
    exact_r = lambda v: Q * pts[v] / Ng
    def fast(cosv, exact_fn):
        out = np.zeros(cosv.shape, np.int64); safe = np.abs(cosv) < 1 - 1e-9
        out[cosv < -1 - 1e-9] = rc.PI_LO_U              # the two circles cannot both be there: pi, the continuous extension
        todo = np.argwhere(~safe & ~(cosv < -1 - 1e-9) & ~(cosv > 1 + 1e-9))
        out[safe] = np.floor((np.arccos(cosv[safe]) - 3e-9) * rc.U).astype(np.int64)
        for idx in todo: out[tuple(idx)] = exact_fn(*idx)
        rng = np.random.default_rng(1); cand = np.argwhere(safe)
        for idx in cand[rng.choice(len(cand), size=min(300, len(cand)), replace=False)] if len(cand) else []:
            c = exact_fn(*idx, cosine=True); a = int(out[tuple(idx)])
            assert a >= 0 and rc.cos_lower(a) >= c and a <= rc.PI_LO_U, "float bound failed the exact check"
        return out
    def h_exact(v, cosine=False):
        x = exact_r(v); c = (Bq * Bq + x * x - 4) / (2 * Bq * x)
        return c if cosine else acos_lb_bis(c)
    def d_exact(v, w, cosine=False):
        x, y = exact_r(v), exact_r(w); c = (x * x + y * y - 4) / (2 * x * y)
        return c if cosine else acos_lb_bis(c)
    assert r.min() > 0.01 and (Q * Q <= Bq * Bq - 4)
    H = fast((Bf * Bf + r * r - 4) / (2 * Bf * r), h_exact)
    X, Y = np.meshgrid(r, r, indexing="ij")
    D = fast((X * X + Y * Y - 4) / (2 * X * Y), d_exact)
    D = np.minimum(D, D.T)
    return pts, pos, H, D, rc.acos_lb(1 - 2 / (Bq * Bq))

def refine(B, c, Ng, boxes, tag, cap=3000):
    """boxes: array (n, 2, k) of undecided boxes on the grid with Ng steps.  Returns (new grid, new boxes)."""
    k = boxes.shape[2]; lo = boxes[:, 0].min(0) * F; hi = boxes[:, 1].max(0) * F; Nf = Ng * F
    npts = len(set(j for a, b in zip(lo, hi) for j in range(a, b + 1)))
    if npts > cap and len(boxes) > 1:                      # hull too big for one table: split the boxes in two groups
        i = int(np.argmax(hi - lo)); med = np.median(boxes[:, 0, i]); left = boxes[boxes[:, 0, i] <= med]; right = boxes[boxes[:, 0, i] > med]
        if len(left) and len(right):
            a = refine(B, c, Ng, left, tag + "L", cap)[1]; b = refine(B, c, Ng, right, tag + "R", cap)[1]
            return Nf, np.concatenate([a, b]) if len(a) + len(b) else np.zeros((0, 2, k), np.int64)
    t0 = time.time(); pts, pos, H, D, alpha = window_tables(B, Nf, lo, hi)
    print(f"  {tag}: grid {Nf}: tables for {len(pts)} points built ({time.time() - t0:.0f} s)", flush=True)
    lo0 = np.array([pos[int(a)] for a in lo], np.int64); hi0 = np.array([pos[int(b)] for b in hi], np.int64)
    leaves = np.zeros((1500000, 2, k), np.int64)
    Bq = Fr(B); Q = Bq - 4 / Bq                           # thresholds of the radial rules on the fine grid
    P2 = math.ceil(2 * Nf / Q); PF = math.floor(2 * Nf / Q)
    RG = np.array([0] + [math.ceil(Fr(v) * Nf / Q) for v in rc.LOWR[1:]], np.int64)
    MOM = np.array([math.ceil(Fr(j * (j - 1), 2) * Nf * Nf / (Q * Q)) for j in range(23)], np.int64)
    st, nodes, nl, md = rc.search(np.array(c, np.int64), H, D, alpha, rc.TAU_UP, P2, PF, RG, MOM,
                                  10 ** 10, leaves, np.zeros(k), False, lo0, hi0, np.array(pts, np.int64), False)
    assert st in (0, 1) and nl <= len(leaves), (st, nl)
    P = np.array(pts, np.int64); out = P[leaves[:nl]]
    print(f"  {tag}: grid {Nf}: hull widths {[int(x) for x in (hi - lo)]} -> {len(pts)} points, nodes {nodes}, undecided boxes {nl}  ({time.time() - t0:.0f} s)", flush=True)
    return Nf, out

if __name__ == "__main__":
    B, N, n, m, idx, levels = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    split = len(sys.argv) > 7; k = n - m
    s = rc.get_setup(B, N); cs = rc.classes(m, k); c = cs[idx]
    leaves = np.zeros((400000, 2, k), np.int64)
    st, nodes, nl, md = rc.search(c, s.H, s.D, s.alpha, rc.TAU_UP, s.P2, s.PF, s.RG, s.MOM, 10 ** 9, leaves, np.zeros(k), False,
                                  np.zeros(k, np.int64), np.full(k, N, np.int64), np.arange(N + 1), True)
    boxes = leaves[:nl].copy(); print(f"class {idx} {c.tolist()}: grid {N}: undecided boxes {nl}", flush=True)
    assert not (boxes[:, 1] == 0).all(1).any()
    groups = {"all": boxes}
    if split: groups = {"A (r1<r2)": boxes[boxes[:, 0, 1] < boxes[:, 0, 2]], "B (r1>r2)": boxes[boxes[:, 0, 1] >= boxes[:, 0, 2]]}
    result = {}
    for name, bx in groups.items():
        Ng = N
        for lev in range(levels):
            if not len(bx): break
            Ng, bx = refine(B, c, Ng, bx, f"class {idx} {name} level {lev + 1}")
        result[name] = dict(grid=Ng, boxes=int(len(bx)), lo=bx[:, 0].min(0).tolist() if len(bx) else None, hi=bx[:, 1].max(0).tolist() if len(bx) else None)
        print(f"RESULT class {idx} {name}: grid {Ng}, undecided boxes {len(bx)}" + (f", hull lo {result[name]['lo']} hi {result[name]['hi']}" if len(bx) else "  -> class part EXCLUDED"), flush=True)
        if len(bx): np.save(f"leaves_{m}_{idx}_{name[0]}_{Ng}.npy", bx)
    json.dump(result, open(f"refine_{m}_{idx}.json", "w"))
