"""Structure table for the best packings of n unit circles in a circle, n = 2..30.

For each n: b = R - 1, the number of circles touching the wall, the largest number of circles the wall
could ever hold, M(b) = floor(pi / asin(1/b)), how the inner circles split into those close enough to the
wall to interact with it (centre farther than b - 2 from the middle) and those that are not, and the
number of contacts."""
import sys, json, math, glob, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import packlib
KNOWN = {2: 2, 3: 2.1547005383792515, 4: 2.414213562373095, 5: 2.7013016167040798, 6: 3, 7: 3, 8: 3.3047648709624866,
         9: 3.613125929752753, 10: 3.8130256313981246, 11: 3.923804400163087, 12: 4.029601922130234, 13: 4.23606797749979, 14: 4.328428543459029}
os.makedirs("unified/small", exist_ok=True)
rows = []
for n in range(2, 31):
    path = f"packings/{n:02d}_seed2026.json" if n >= 15 else f"unified/small/{n:02d}.json"
    if not os.path.exists(path):
        st = packlib.contacts(packlib.search(n, 200, 2026)); packlib.save(st, path)
    z = json.load(open(path)); R = float(z["R"]); b = R - 1
    if n in KNOWN: assert abs(R - KNOWN[n]) < 1e-7, (n, R, KNOWN[n])
    loose = set(z["loose"]); wall = [i for i in z["wall"] if i not in loose]
    r = [math.hypot(x, y) for x, y in zip(z["x"], z["y"])]
    alpha = 2 * math.asin(1 / b) if b >= 1 else math.pi
    M = int(math.pi / math.asin(min(1, 1 / b)) + 1e-9)
    q = b - 4 / b
    inner = [i for i in range(n) if i not in wall and i not in loose]
    near = [i for i in inner if r[i] > b - 2 + 1e-7]
    touch = [e for e in z["touch"] if e[0] not in loose and e[1] not in loose]
    ww = sum(1 for i, j in touch if i in wall and j in wall)
    rows.append(dict(n=n, R=R, wall=len(wall), loose=len(loose), M=M, slack=(2 * math.pi - len(wall) * alpha) / alpha, inner=len(inner), near=len(near),
                     deep=len(inner) - len(near), contacts=len(touch) + len(wall), held=n - len(loose), ww=ww, rmax_inner=max([r[i] for i in inner], default=0), q=q))
json.dump(rows, open("unified/table.json", "w"), indent=1)
print(" n     R      wall loose  M(b)  full?  spare-arc  inner(near+deep)  contacts/2held  wall-wall  max inner r / q")
for t in rows:
    print(f"{t['n']:2d} {t['R']:.6f}  {t['wall']:3d} {t['loose']:4d} {t['M']:5d}   {'yes' if t['wall'] + t['loose'] >= t['M'] and t['wall'] <= t['M'] else 'NO ':3s}  {t['slack']:7.3f}   {t['inner']:3d} ({t['near']:2d}+{t['deep']:2d})        {t['contacts']:3d}/{2 * t['held']:3d}       {t['ww']:3d}      {t['rmax_inner']:.3f} / {t['q']:.3f}")
