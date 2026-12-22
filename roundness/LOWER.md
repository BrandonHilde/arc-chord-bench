# Every closed convex surface has a pair of points with arc ÷ chord at least 1.357

Take a closed convex surface, such as the skin of any solid without dents. Two of its points have an *arc* (shortest distance along the
surface) and a *chord* (straight distance). The surface's *distortion* is the largest arc ÷ chord.

**Known before.** Every closed surface, in every dimension, has distortion at least π/(2√2) = 1.1107 (Gromov and Pansu). That is the lower limit given for
spheres by S. Baader, L. Studer and R. Züst ([arXiv:1904.07824](https://arxiv.org/abs/1904.07824), 2019), who ask for the smallest possible value.

**Theorem.** Let K be a convex body in N-dimensional space, N ≥ 2, and let θ be the angle with cos θ = −1/N. The surface of K has distortion at least

    cos(θ/2) + (θ/2)·sin(θ/2).

| Space | Lower limit |
|---|---|
| ordinary space, N = 3 | 1.3573 |
| N = 4 | 1.3331 |
| N = 8 | 1.2974 |
| every N | (1 + π/4)/√2 = 1.2624 |

It is for convex surfaces only. For surfaces with dents, 1.1107 is still the best limit we know.

## Proof

**1. Two touching points far apart.** Let B be a largest ball inside K. Scale and move so that B has radius 1 and centre 0. Let T be the set of
points where B touches the surface. T is not inside any open half of the sphere, because otherwise B could be moved away from T and made larger. So 0 is a weighted average
Σλᵢuᵢ of at most N + 1 points of T. If all pairs had uᵢ·uⱼ > −1/N, then

    0 = |Σλᵢuᵢ|² > Σλᵢ² − (1 − Σλᵢ²)/N ≥ 0,      since Σλᵢ² ≥ 1/(N+1),

which is impossible. So two touching points u, w have an angle of at least θ between them.

**2. Two opposite points near the ball.** The planes touching B at u and w also touch K, so x·u ≤ 1 and x·w ≤ 1 for all x in K. Turn a direction v from u to −w. For each v,
compare how far K reaches in direction v and in direction −v. At v = u the first is 1, the least possible. At v = −w the second is 1. So in between they are
equal: for some v on the way, both ρv and −ρv are on the surface. Then

    ρ(v·u) ≤ 1   and   ρ(−v·w) ≤ 1.

The directions u and −w are at most π − θ apart, so v is within (π − θ)/2 of one of them. Hence ρ ≤ 1/cos((π−θ)/2) = 1/sin(θ/2).

**3. Around the ball.** A path on the surface from ρv to −ρv stays outside the open ball B. Its length is at least 2(√(ρ² − 1) + arcsin(1/ρ)): straight to the ball,
around it, and straight on. The chord is 2ρ. With sin β = 1/ρ, arc ÷ chord is at least cos β + β sin β. This grows with β, and β ≥ θ/2. ∎

## How close is this to the truth?

| | Lower limit (this page) | Best example |
|---|---|---|
| Closed convex surface in ordinary space | 1.3573 | below 1.52 ([`CONVEX.md`](CONVEX.md)) |
| Closed convex surfaces, all dimensions | 1.2624 | below 1.4 ([`HIGHDIM.md`](HIGHDIM.md)) |

The surface in [`PROOF.md`](PROOF.md) is below 1.51, but it has slight dents, so this limit does not cover it.

In high dimension the smallest possible worst ratio is between 1.262 and 1.4.

**The lower limit may be almost exact there.** The shape in `HIGHDIM.md`, taken to its limit (ε → 0, N → ∞), is the set of points at distance 1 from the region where every coordinate
is ≤ 0. `limit_shape.py` searches for its worst pair. From about 300 starts with 2, 3 and 4 active coordinates it always ended near the same kind of pair, (1, −1.05) and (−1.05, 1),
with ratio 1.2641. The lower limit is 1.2625. This is a numerical search, not a proof. What is proved for that shape is 1.4.

## Checks

- **Lean:** [`lean/Roundness/Lower.lean`](../lean/Roundness/Lower.lean) proves the theorem for every N, with no gaps. It also proves that the limit is above 1.262 in every dimension and above 1.356 for N = 3.
- `lower_check.py` tests steps 1 and 2 on about 6,000 random solids with flat faces in dimensions 2, 3, 4 and 6. None broke them.
- We found no earlier statement of this limit, but cannot be certain there is none. The older literature is hard to search: a 1948 paper by V. A. Zalgaller has a closely related title, and we
  could not get a copy. No mathematician has reviewed this page.
