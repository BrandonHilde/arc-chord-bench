# In high dimensions the worst arc ÷ chord can be below √2

**Question** (S. Baader, L. Studer, R. Züst, [arXiv:1904.07824](https://arxiv.org/abs/1904.07824), Question 3): can the distortion of an
n-sphere embedded in Euclidean space be √2, or even smaller? *Distortion* is the largest value of distance along the surface ÷ straight
distance over all pairs of points. The best
high-dimensional examples in that paper, the regular simplexes, have √(2 + 2/n), which is above √2 for every n.

**Theorem.** For 0 < ε < 1 let S = S(N, ε) be the convex surface in R^N given by |x₊|² + ε|x₋|² = 1. Here x₊ is x with its negative
coordinates set to 0, and x₋ = (−x)₊. Then for each ε, as N grows, the distortion of S has upper limit at most √1.95 + 2√ε.
In particular, **for every n ≥ 2·10²⁰ there is a convex n-sphere in R^(n+1) with distortion below 1.4 < √2 = 1.4142.**

So the answer to the question is yes. The shape is a long ellipsoid-like body, short in every positive coordinate direction and long in every
negative one. The size 2·10²⁰ comes from the method. Quick numerical
searches (not included here, and not proof) suggest that S(N, ε) is already below √2 from about N = 14, and rounded simplexes from about dimension 8.

*Status: the theorem is fully proved in Lean ([`lean/Roundness/Main.lean`](../lean/Roundness/Main.lean), `main_theorem`), with no gaps. The written proof below
is the same argument and uses only exact fractions. Not reviewed by a mathematician. We found no
earlier answer in the literature, but cannot be certain there is none.*

## 1. Three basic facts

Write G(x) = |x₊|² + ε|x₋|² = Σ γ(xᵢ), with γ(s) = s² for s ≥ 0 and εs² for s < 0. √G is convex (it is the length of the vector with entries
max(xᵢ, −√ε xᵢ) ≥ 0), so K = {G ≤ 1} is a convex body with 0 inside it, and S = ∂K is a topological (N−1)-sphere. On S, |x| ≤ 1/√ε. Write d for distance along S.

**Fact 1.** If a curve from p to q (both on S) stays in {G ≥ 1}, then d(p, q) ≤ its length. (The nearest-point map onto the convex body K does
not increase lengths, and it sends the outside of K to S.)

**Fact 2.** If p, q are on S and ℓ = |p − q| < √ε, then d(p, q) ≤ ℓ + ℓ²/(2√ε).
*Proof.* Let v(x) = x₊ − εx₋ = ½∇G and n = v/|v|. Since γ″ ≤ 2, G(x + h) ≤ G(x) + 2v(x)·h + |h|². Hence the ball of radius √ε touching S at p from
inside lies in K, because |v(p)|² ≥ εG(p) = ε. As q is not inside that ball, h = (p − q)·n(p) satisfies 0 ≤ h ≤ ℓ²/(2√ε). Go from p to q + h n(p), which
lies in the tangent plane at p, then straight to q. The first piece is outside K because K is on one side of that plane. The second is outside K because
n(p)·n(q) ≥ 0, which holds since |v(p) − v(q)| ≤ ℓ < √ε ≤ |v(p)|. The length is at most ℓ + h. ∎

**Fact 3.** If a, b ≥ 0 then γ(a − b) ≥ a² + εb² − 2ab. (For a ≥ b the left side is a² − 2ab + b². For a < b the difference is
(1 − ε)(2ab − a²) ≥ 0.)

## 2. The recipe

Time t runs from 0 to 1, and u = 1 − t. Let φ = 2t² for t ≤ ½ and 1 − 2u² after, so φ(1−t) = 1 − φ(t). Let

    ψ = 1 − (1−φ)²,    r = ((t − 0.3)/0.7)² for t ≥ 0.3 and 0 before,    r̃(t) = r(1−t),    a = (11/6)u − ½u³.

For 0 ≤ δ ≤ 1 let

    f = (1−φ)·(1 + δφ(½ + ½δ − ⅓δφ)),    g(t) = f(1−t).

These are piecewise polynomials. f goes from 1 to 0 and g from 0 to 1. Everything below is exact arithmetic.

| | Statement, for all 0 ≤ δ ≤ 1 | |
|---|---|---|
| (a) | ∫r′² = 40/21 and ∫ψ′² = 172/105 | both < 1.95 |
| (b) | ∫f′² = ∫g′² = 4/3 + (46/315)δ² + (32/315)δ³ + (1649/41580)δ⁴ | ≤ 1.6207 |
| (c) | ∫f′² + (1−δ)∫f′g′ = (4/3)δ + (16/105)δ² + (62/315)δ³ − (32/945)δ⁴ − (389/13860)δ⁵ | ≤ 1.95 δ |
| (d) | −∫f′r′ + ∫((√r·a)′)² = 218/245 + (37729/183750)δ + (1237382/9646875)δ² + 39148781/54000000 | ≤ 1.9484 |
| (e) | f ≥ 1 − φ, and f ≤ a² where t ≥ 0.3 | |
| (f) | f² + g² + 2(1−δ)fg ≥ 1 | |

*Proof of (e), (f).* f grows with δ, so for f ≤ a² take δ = 1. For t ≥ ½ and w = u² ≤ ¼, a² ≥ f says (11/6 − w/2)² ≥ (2/3)(5 − 2w − 4w²), that is
1/36 − w/2 + (35/12)w² ≥ 0, which has negative discriminant. For 0.3 ≤ t ≤ ½ it is a polynomial inequality in t, checked by the script. For (f) put
m = φ(1−φ) ≤ ¼. Expanding, the left side minus 1 is

    2δ²m · { (1−δ)/6 + m[ ½(1 + ⅔δ)² − ⅔δ − δ(¼(1+δ)² − (δ/6)(1+δ) + δ²m/9) ] },

and the square bracket equals ½ − δ/4 − δ²/9 − (1/12 + m/9)δ³. That falls as δ and m grow, so it is least at δ = 1, m = ¼, where it is 1/36. ∎

**Consequence of (e), (f).** If P, R are vectors with |P| ≥ |R| and P·R = (1−δ)|P||R|, then

    |fP + gR|² ≥ (1−ψ)|P|² + ψ|R|².                                                                          (1)

If P = 0 then R = 0 and this is clear. Otherwise, with ρ = |R|/|P| ≤ 1, the difference divided by |P|² is A₀ + A₁ρ + A₂ρ², where A₀ = f² − (1−φ)² ≥ 0 and A₁ = 2(1−δ)fg ≥ 0. So it is at least
ρ²(A₀ + A₁ + A₂) = ρ²(f² + 2(1−δ)fg + g² − 1) ≥ 0. Also, by (b) and (c), and clearly if P = 0,

    ∫|f′P + g′R|² = |P|²[ (1−ρ)²∫f′² + 2ρ(∫f′² + (1−δ)∫f′g′) ] ≤ 1.95 |P|²[ (1−ρ)² + 2ρδ ] = 1.95 |P − R|².     (2)

## 3. Main step: an unused direction

**Proposition.** Let p, q be on S with p_j = q_j = 0 for some j. Then d(p, q) ≤ (√1.95 + 2√ε)|p − q|.

*Proof.* By symmetry we may assume |p₊| ≥ |q₊|. If q₊ ≠ 0, let 1 − δ be the cosine of the angle between p₊ and q₊, which is between 0 and 1.
If q₊ = 0, let δ = 1. Either way p₊·q₊ = (1−δ)|p₊||q₊|. Let ℓ = |p − q|, which we may assume is not 0. Sort the coordinates i ≠ j:

| Set | Signs | Recipe yᵢ(t) |
|---|---|---|
| P | pᵢ ≥ 0, qᵢ ≥ 0 | pᵢf + qᵢg |
| A | pᵢ > 0 > qᵢ | pᵢf − \|qᵢ\|r |
| B | pᵢ < 0 < qᵢ | qᵢg − \|pᵢ\|r̃ |
| M | pᵢ ≤ 0, qᵢ ≤ 0, not both 0 | −(1−ψ)\|pᵢ\| − ψ\|qᵢ\| |

Put X_A = Σ_A pᵢ|qᵢ| and X_B = Σ_B |pᵢ|qᵢ. Let k₁ = a√r and k₂(t) = k₁(1−t), and y_j = √(εℓ² + 2X_A k₁² + 2X_B k₂²). The full path has three parts. First raise
coordinate j from 0 to √ε ℓ, standing at p. Then follow y(t). Then lower coordinate j to 0, standing at q. The first and last parts have total length 2√ε ℓ and are
outside K.

*The path stays outside K.* Use Fact 3 with pᵢf and |qᵢ|r on A, and similarly on B. With (1) for P = p₊, R = q₊ this gives

    G(y) ≥ (1−ψ)|p₊|² + ψ|q₊|² + ε[ Σ_A qᵢ²r² + Σ_B pᵢ²r̃² + Σ_M ((1−ψ)|pᵢ| + ψ|qᵢ|)² ] − 2X_A f r − 2X_B g r̃ + y_j².

By (e), f r ≤ k₁² and g r̃ ≤ k₂². Subtract from 1 = (1−ψ)G(p) + ψG(q):

    1 − G(y) ≤ −εℓ² + ε[ Σ_A qᵢ²(ψ − r²) + Σ_B pᵢ²(1 − ψ − r̃²) + Σ_M ψ(1−ψ)(|pᵢ| − |qᵢ|)² ] ≤ 0.

*Its length.* The middle part has length at most (∫|y′|²)^½. The pieces of ∫|y′|² are:

- **p₊f + q₊g:** at most 1.95 |p₊ − q₊|² by (2).
- **New negative parts:** Σ_A qᵢ²∫r′² + Σ_B pᵢ²∫r̃′² − 2X_A∫f′r′ − 2X_B∫g′r̃′.
- **M:** Σ_M (pᵢ − qᵢ)²∫ψ′².
- **Coordinate j:** at most 2X_A∫k₁′² + 2X_B∫k₂′², because the length of a vector changes no faster than the vector.

Reversing time turns the B terms into the A terms. By (a) and (d) the total is at most

    1.95 [ |p₊ − q₊|² + Σ_A qᵢ² + Σ_B pᵢ² + 2X_A + 2X_B + Σ_M (pᵢ − qᵢ)² ] = 1.95 ℓ².   ∎

## 4. End of the proof

Take any p, q on S with ℓ = |p − q|. If ℓ ≤ √ε/2, Fact 2 gives d ≤ 1.25 ℓ. So let ℓ > √ε/2. Since |p|² + |q|² ≤ 2/ε, some coordinate j has
p_j² + q_j² ≤ σ² = 2/(εN). Set that coordinate to 0 and rescale to return to S, giving p°, q°. Each point moves at most η = σ + σ²/√ε if σ² ≤ ½, so by Fact 2 at most
1.25η along S if η ≤ √ε/2. By the Proposition,

    d(p, q) ≤ 2.5η + (√1.95 + 2√ε)(ℓ + 2η).

For fixed ε, η → 0 as N → ∞ while ℓ > √ε/2, which proves the limit. With ε = 10⁻⁶ and N ≥ 2·10²⁰: σ ≤ 10⁻⁷ and η ≤ 1.0001·10⁻⁷. The ratio is at most
1.39643 + 0.002 + 0.00106 < 1.3995.   ∎

## 5. Checks

- **Lean** proves the theorem as stated for every N ≥ 2·10²⁰: K is convex and compact, its surface is homeomorphic to the sphere, and any two of its points are joined by a
  curve on it of length at most 1.4 times the chord. To rebuild: `cd lean && lake build Roundness`.
- `fractions_check.py` recomputes every integral in section 2 with exact fractions, and proves each inequality with exact arithmetic.
- `attack.py` is a sanity test of the Proposition, not part of the proof. It builds the actual path on the actual surface for random pairs, and hill-climbs to make it as long as
  possible. A quarter of the points have no positive coordinate. For ε from 10⁻² to 10⁻⁶ the path never entered K and never passed the allowed length or energy.
  It catches big mistakes (such as leaving out εℓ²) but misses small ones (such as k₁ 10% too large).
