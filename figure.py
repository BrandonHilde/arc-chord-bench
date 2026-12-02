"""A sample of the described shape: a horizontal line, the largest circle centred on it, a second circle
centred on it further along, and two circles centred off the line. Prints the arc/chord ratios and
writes shape.svg."""
import mpmath as mp
mp.mp.dps = 30

# (name, centre x, centre y, radius) in whole numbers
circles = [("largest, centre on the line", 0, 0, 10), ("second, centre on the line", 14, 0, 6),
           ("off the line (above)", -4, 6, 8), ("small, off the line (below), moved right", 17, -2, 3)]
colors = ["#1f5fa8", "#b5482a", "#2e7d4f", "#7a4fa3"]

pts = []  # (x, circle index)
for i, (_, a, b, r) in enumerate(circles):
    h = mp.sqrt(r * r - b * b)
    pts += [(a - h, i), (a + h, i)]
pts.sort()
labels = "ABCDEFGH"
print("labelled points, left to right:")
for (x, i), L in zip(pts, labels):
    print(f"  {L}: x = {mp.nstr(x, 8):>10}   on the circle '{circles[i][0]}'")

print("\npairs of points on the same circle:")
for i, (name, a, b, r) in enumerate(circles):
    P = [L for (x, j), L in zip(pts, labels) if j == i]
    t = mp.mpf(abs(b)) / r
    chord = 2 * mp.sqrt(r * r - b * b)
    short, long_ = mp.acos(t) / mp.sqrt(1 - t * t), mp.acos(-t) / mp.sqrt(1 - t * t)
    print(f"  {P[0]}-{P[1]}  ({name}): straight {mp.nstr(chord, 8)}, t = {abs(b)}/{r},"
          f" short way {mp.nstr(short, 12)}, long way {mp.nstr(long_, 12)}")
print("  for reference: pi/2 =", mp.nstr(mp.pi / 2, 12), "  2pi/(3 sqrt3) =", mp.nstr(2 * mp.pi / (3 * mp.sqrt(3)), 12),
      "  4pi/(3 sqrt3) =", mp.nstr(4 * mp.pi / (3 * mp.sqrt(3)), 12))

# a path that changes circle: from the far left of the largest circle, along it to where it meets the
# second circle, then along the second circle to its far right end
R, r, c = 10, 6, 14
alpha = mp.acos(mp.mpf(R * R + c * c - r * r) / (2 * R * c))   # at the centre of the largest circle
beta = mp.acos(mp.mpf(r * r + c * c - R * R) / (2 * r * c))    # at the centre of the second circle
arc = R * (mp.pi - alpha) + r * (mp.pi - beta)
print("\na path that changes circle (far left of the largest, over the top, to the far right of the second):")
print(f"  curved {mp.nstr(arc, 12)}, straight {R + c + r}, ratio {mp.nstr(arc / (R + c + r), 12)}"
      f"   [angles have cosines {R*R + c*c - r*r}/{2*R*c} and {r*r + c*c - R*R}/{2*r*c}]")

# ---- drawing ----
S, ox, oy = 23, 300, 340
W, H = 860, 700
out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica, Arial, sans-serif">',
       f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>']
for (name, a, b, r), col in zip(circles, colors):
    out.append(f'<circle cx="{ox + a*S}" cy="{oy - b*S}" r="{r*S}" fill="none" stroke="{col}" stroke-width="2.5"/>')
    out.append(f'<circle cx="{ox + a*S}" cy="{oy - b*S}" r="3.5" fill="{col}"/>')
out.append(f'<line x1="20" y1="{oy}" x2="{W-20}" y2="{oy}" stroke="#222" stroke-width="2"/>')
for k, ((x, i), L) in enumerate(zip(pts, labels)):
    px = ox + float(x) * S
    dy = -14 if k % 2 == 0 else 26
    out.append(f'<circle cx="{px:.1f}" cy="{oy}" r="5" fill="#fff" stroke="{colors[i]}" stroke-width="2.5"/>')
    out.append(f'<text x="{px:.1f}" y="{oy + dy}" font-size="17" font-weight="700" text-anchor="middle" fill="{colors[i]}">{L}</text>')
short = ["largest circle, centre on the line", "second circle, centre on the line",
         "circle centred above the line", "small circle, below the line"]
legend = []
for i in range(len(circles)):
    P = [L for (x, j), L in zip(pts, labels) if j == i]
    legend.append(f"{P[0]}-{P[1]}: {short[i]}")
for k, (txt, col) in enumerate(zip(legend, colors)):
    out.append(f'<rect x="{40 + 400*(k % 2)}" y="{612 + 30*(k // 2)}" width="18" height="5" fill="{col}"/>')
    out.append(f'<text x="{66 + 400*(k % 2)}" y="{621 + 30*(k // 2)}" font-size="15" fill="#222">{txt}</text>')
out.append('</svg>')
open("shape.svg", "w").write("\n".join(out))
print("\nwrote shape.svg")
