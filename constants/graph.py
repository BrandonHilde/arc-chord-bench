"""Draws graph.svg: arc against chord in round, straight and saddle space, with the constants as points."""
from math import pi, sin, sinh, sqrt, log, e
W, H, L, T, sx, sy = 1400, 1010, 90, 150, 185, 215
ink, soft, grid, surf = "#191919", "#666666", "#e4e4e4", "#ffffff"; ROUND, FLAT, SADDLE = "#257de0", "#00b894", "#f47230"
X = lambda s: L+s*sx; Y = lambda c: T+(3-c)*sy; o = []
def text(x, y, t, size=17, fill=ink, anchor="start", weight=400): o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" stroke="#ffffff" stroke-width="5" stroke-linejoin="round" paint-order="stroke" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
def line(x1, y1, x2, y2, c=grid, w=1, extra=""): o.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c}" stroke-width="{w}" {extra}/>')
def curve(f, a, b, c): o.append('<polyline fill="none" stroke-linejoin="round" stroke-linecap="round" stroke-width="3" stroke="%s" points="%s"/>' % (c, " ".join(f"{X(a+(b-a)*i/300):.1f},{Y(f(a+(b-a)*i/300)):.1f}" for i in range(301))))
circle = lambda s: 2*sin(s/2); saddle = lambda s: 2*sinh(s/2)
text(L-50, 48, "Constants as pairs of points: along the curve, and straight across", 30, weight=600)
text(L-50, 82, "Pick two points in a space. Read the distance along the space on the bottom axis and the straight distance on the left axis.", 18, soft)
for c in (1, 2, 3): line(X(0), Y(c), X(6.7), Y(c)); 
for c in (0, 1, 2, 3): text(X(0)-14, Y(c)+6, str(c), 16, soft, "end")
line(X(0), Y(0), X(6.7), Y(0), "#b5b5b5")
for s in range(0, 7): text(X(s), Y(0)+26, str(s), 16, soft, "middle")
text(X(6.7), Y(0)+54, "Along the curve (arc)", 17, soft, "end"); text(L-50, Y(3)-18, "Straight across (chord)", 17, soft)
P = [(pi/2, circle(pi/2), ROUND, "h"), (3*pi/5, circle(3*pi/5), ROUND, "h"), (2*pi/3, circle(2*pi/3), ROUND, "h"), (pi, 2, ROUND, "v"), (2*pi, 0, ROUND, ""), (log(2), saddle(log(2)), SADDLE, "v"), (2*log((1+sqrt(5))/2), 1, SADDLE, "v"), (2, saddle(2), SADDLE, "h")]
for s, c, col, way in P:                                  # guide to the axis on which the constant is read
    if way == "h": line(X(0), Y(c), X(s), Y(c), soft, 1, 'stroke-opacity=".45"')
    if way == "v": line(X(s), Y(c), X(s), Y(0), soft, 1, 'stroke-opacity=".45"')
curve(lambda s: s, 0, 2.86, FLAT); curve(circle, 0, 2*pi, ROUND); curve(saddle, 0, 2.29, SADDLE)
for s, c, col, _ in P: o.append(f'<circle cx="{X(s):.1f}" cy="{Y(c):.1f}" r="7" fill="{col}" stroke="{surf}" stroke-width="2"/>')
text(X(pi/2)+16, Y(sqrt(2))+16, "√2 = 1.414, a quarter turn"); text(X(3*pi/5)+16, Y(circle(3*pi/5))+12, "Golden ratio = 1.618, 3/10 of a turn"); text(X(2*pi/3)+16, Y(sqrt(3))+9, "√3 = 1.732, a third of a turn")
text(X(pi), Y(2)-18, "π = 3.142, half a turn", anchor="middle"); text(X(5.82), Y(0)-14, "2π, a full turn", anchor="end")
text(X(log(2))+14, Y(.40), "ln 2 = 0.693"); text(X(log(2))+14, Y(.40)+22, "(chord 1/√2)", 15, soft); text(X(2*log((1+sqrt(5))/2))+14, Y(.17), "2 ln(golden ratio) = 0.962 (chord 1)")
text(X(2)-16, Y(saddle(2))-14, "e = 2.718", anchor="end"); text(X(2)-16, Y(saddle(2))+22, "(arc 2, chord e − 1/e)", 15, soft, "end")
text(X(2.29)-14, Y(3)+20, "Saddle space", weight=600, anchor="end"); text(X(2.86)+14, Y(2.86)+18, "Straight space", weight=600)
text(X(5.05), Y(circle(5.05))-34, "Round space", weight=600); text(X(5.05), Y(circle(5.05))-12, "(half of a sine wave)", 16, soft)
bx, by = X(3.95), Y(3)+22
text(bx, by, "From the whole curve, not one point", weight=600)
for i, (a, b) in enumerate([("Catalan’s constant 0.916", "circle: average arc ÷ chord, times π/4"), ("ln 2 again", "circle: average (arc ÷ chord)², halved"), ("ζ(3) = 1.202 and Euler’s γ = 0.577", "saddle: weighted areas of arc ÷ chord")]):
    text(bx, by+30+i*48, a, 17); text(bx, by+50+i*48, b, 15, soft)
y0 = Y(0)+92; line(L-50, y0, W-50, y0)
text(L-50, y0+32, "Not on the graph: constants with no natural point", weight=600)
text(L-50, y0+58, "The fine-structure constant, five particle mass and magnetism ratios, the weak mixing angle and Feigenbaum’s constant fit these curves", 16, soft)
text(L-50, y0+80, "no better than random numbers of the same size do. A point placed there would be chosen by us, not by the geometry.", 16, soft)
svg = f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="-apple-system, Helvetica Neue, Arial, sans-serif"><rect width="{W}" height="{H}" fill="{surf}"/>' + "\n".join(o) + "</svg>"
open("graph.svg", "w").write(svg)
