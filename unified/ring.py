"""How does the outer ring close?  For each packing, go round the wall and record how each wall circle is
linked to the next: 1 = they touch, 2 = one inner circle touches both, 3 = a bridge of two inner circles, ...
Also test the angular budget: (wall count)*alpha + sum over inner circles of max(0, 2h - alpha) against 2 pi."""
import json, math, os
from collections import deque
for n in range(2, 31):
    path = f"packings/{n:02d}_seed2026.json" if n >= 15 else f"unified/small/{n:02d}.json"
    z = json.load(open(path)); b = z["R"] - 1; loose = set(z["loose"]); wall = [i for i in z["wall"] if i not in loose]
    X, Y = z["x"], z["y"]; r = [math.hypot(x, y) for x, y in zip(X, Y)]
    adj = {i: set() for i in range(n)}
    for i, j in z["touch"]:
        if i in loose or j in loose: continue
        adj[i].add(j); adj[j].add(i)
    order = sorted(wall, key=lambda i: math.atan2(Y[i], X[i])); W = set(wall); links = []
    for a, c in zip(order, order[1:] + order[:1]):
        if len(order) == 2 and links: break
        dist = {a: 0}; dq = deque([a]); found = None
        while dq and found is None:
            u = dq.popleft()
            for v in adj[u]:
                if v == c: found = dist[u] + 1; break
                if v in W or v in dist: continue
                dist[v] = dist[u] + 1; dq.append(v)
        links.append(found if found else 0)
    alpha = 2 * math.asin(min(1, 1 / b))
    h = lambda s: math.acos(max(-1, min(1, (b * b + s * s - 4) / (2 * b * s)))) if s > b - 2 + 1e-9 and s > 0 else 0.0
    inner = [i for i in range(n) if i not in W and i not in loose]
    budget = len(wall) * alpha + sum(max(0.0, 2 * h(r[i]) - alpha) for i in inner)
    print(f"{n:2d}  wall {len(wall):2d}  loose {len(loose)}  links {''.join(str(x) for x in links):18s} budget used {budget / (2 * math.pi):.4f}")
