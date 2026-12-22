# In high dimensions the worst arc ÷ chord can be below √2

**Question** (S. Baader, L. Studer, R. Züst, [arXiv:1904.07824](https://arxiv.org/abs/1904.07824), Question 3): can the distortion of an
n-sphere embedded in Euclidean space be √2, or even smaller? *Distortion* is the largest value of distance along the surface ÷ straight
distance over all pairs of points. The best examples in that paper, the regular simplexes, have √(2 + 2/n), which is above √2 for every n.

**Theorem.** For 0 < ε < 1 let S = S(N, ε) be the convex surface in R^N given by |x₊|² + ε|x₋|² = 1. Here x₊ is x with its negative
coordinates set to 0, and x₋ = (−x)₊. Then for each ε, as N grows, the distortion of S has upper limit at most √1.93 + 2√ε.
In particular, **for every n ≥ 2·10¹⁷ there is a convex n-sphere in R^(n+1) with distortion below 1.4 < √2 = 1.4142.**

So the answer to the question is yes. The shape is a long ellipsoid-like body, short in every positive coordinate direction and long in every
negative one. The size 2·10¹⁷ comes from the method. Numerical searches with rounded simplexes suggest that dimension 8 or less is enough.

*Status: complete written proof. One inequality in two variables is checked by computer with interval arithmetic (`highdim.c`). Not
reviewed by a mathematician. We found no earlier answer in the literature, but cannot be certain there is none.*

## 1. Three basic facts

Write G(x) = |x₊|² + ε|x₋|² = Σ γ(xᵢ), with γ(s) = s² for s ≥ 0 and εs² for s < 0. √G is convex, so K = {G ≤ 1} is a convex body with 0
inside it, and S = ∂K is a topological (N−1)-sphere. On S, |x| ≤ 1/√ε. Write d for distance along S.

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

On 0 ≤ t ≤ 1 let φ = 2t² for t ≤ ½ and 1 − 2(1 − t)² after, and

    ω = πφ/2,    ψ = 1 − (1 − φ)²,    r(t) = ((t − 0.3)/0.7)² for t ≥ 0.3 and 0 before,    r̃(t) = r(1 − t).

For ρ in (0, 1] and c in [0, 1] let Λ² = 1 − ψ + ψρ², N² = cos²ω + ρ² sin²ω + 2ρc sin ω cos ω, f = Λ cos ω / N, g = Λ sin ω / N.
All of these are Lipschitz, f goes from 1 to 0, and g from 0 to 1.

**Lemma (computer-checked).** For all ρ in (0, 1] and c in [0, 1], each of these is at most 1.93:

    P1 = ((1+ρ)²/4) ∫ ψ′²/Λ²,      P2 = (ρ(1+c)/2) ∫ Λ²ω′²/N⁴,
    XA = ∫ (√f (√r)′ − √r (√f)′)²,      XB = ∫ (√g (√r̃)′ − √r̃ (√g)′)².

Also ∫ r′² = 40/21 < 1.93, and ∫ ψ′² = P1 at ρ = 1. The largest of these numbers is about 1.9098, at ρ = 1, c = 0. Since
f′r′ = 4 √f (√f)′ √r (√r)′, expanding the squares gives

    XA = −∫ f′r′ + ∫ ((√(f r))′)²,      XB = −∫ g′r̃′ + ∫ ((√(g r̃))′)².                                   (1)

## 3. Main step: an unused direction

**Proposition.** Let p, q be on S with p_j = q_j = 0 for some j. Then d(p, q) ≤ (√1.93 + 2√ε)|p − q|.

*Proof.* By continuity (Fact 2) we may assume p₊, q₊ ≠ 0, and by symmetry α = |p₊| ≥ |q₊| = ρα. Let c be the cosine of the angle between p₊ and q₊,
so 0 ≤ c ≤ 1, and ℓ = |p − q|. Sort the coordinates i ≠ j:

| Set | Signs | Recipe yᵢ(t) |
|---|---|---|
| P | pᵢ ≥ 0, qᵢ ≥ 0 | pᵢf + qᵢg |
| A | pᵢ > 0 > qᵢ | pᵢf − \|qᵢ\|r |
| B | pᵢ < 0 < qᵢ | qᵢg − \|pᵢ\|r̃ |
| M | pᵢ ≤ 0, qᵢ ≤ 0, not both 0 | −(1−ψ)\|pᵢ\| − ψ\|qᵢ\| |

Put X_A = Σ_A pᵢ|qᵢ|, X_B = Σ_B |pᵢ|qᵢ, Q = f r X_A + g r̃ X_B, and y_j = √(εℓ² + 2Q). The full path has three parts. First raise coordinate j from 0 to √ε ℓ,
standing at p. Then follow y(t). Then lower coordinate j to 0, standing at q. The first and last parts have total length 2√ε ℓ and are outside K.

*The path stays outside K.* The vector p₊f + q₊g has squared length α²Λ² = (1−ψ)|p₊|² + ψ|q₊|², by the choice of N. Fact 3 with a = pᵢf, b = |qᵢ|r on A, and
similarly on B, gives

    G(y) ≥ α²Λ² + ε[ Σ_A qᵢ²r² + Σ_B pᵢ²r̃² + Σ_M ((1−ψ)|pᵢ| + ψ|qᵢ|)² ] − 2Q + y_j².

Subtract this from 1 = (1−ψ)G(p) + ψG(q) = α²Λ² + ε[(1−ψ)|p₋|² + ψ|q₋|²]:

    1 − G(y) ≤ 2Q − y_j² + ε[ Σ_A qᵢ²(ψ − r²) + Σ_B pᵢ²(1 − ψ − r̃²) + Σ_M ψ(1−ψ)(|pᵢ| − |qᵢ|)² ] ≤ 2Q − y_j² + εℓ² = 0.

*Its length.* The middle part has length at most (∫|y′|²)^½. Add up the pieces of ∫|y′|².

- **p₊f + q₊g** has length αΛ and turns through an angle χ with χ′ = ρ√(1−c²) ω′/N². So its share is α²∫(Λ′² + Λ²χ′²) = α²[(1−ρ)²P1 + 2ρ(1−c)P2], at most
  1.93 α²[(1−ρ)² + 2ρ(1−c)] = 1.93 |p₊ − q₊|².
- **New negative parts** add Σ_A qᵢ²∫r′² + Σ_B pᵢ²∫r̃′² − 2X_A∫f′r′ − 2X_B∫g′r̃′.
- **M** adds Σ_M (pᵢ − qᵢ)²∫ψ′².
- **Coordinate j:** |y_j′| ≤ |(√(2Q))′|, and (√(u² + w²))′² ≤ u′² + w′². So it adds at most 2X_A∫((√(f r))′)² + 2X_B∫((√(g r̃))′)².

By (1) and the Lemma the total is at most

    1.93 [ |p₊ − q₊|² + Σ_A qᵢ² + Σ_B pᵢ² + 2X_A + 2X_B + Σ_M (pᵢ − qᵢ)² ] = 1.93 ℓ².   ∎

## 4. End of the proof

Take any p, q on S with ℓ = |p − q|. If ℓ ≤ √ε/2, Fact 2 gives d ≤ 1.25 ℓ. So let ℓ > √ε/2. Since |p|² + |q|² ≤ 2/ε, some coordinate j has
p_j² + q_j² ≤ σ² = 2/(εN). Set that coordinate to 0 and rescale to return to S, giving p°, q°. Each point moves at most η = σ + σ²/√ε if σ² ≤ ½, so by Fact 2 at most
1.25η along S if η ≤ √ε/2. By the Proposition,

    d(p, q) ≤ 2.5η + (√1.93 + 2√ε)(ℓ + 2η).

For fixed ε, η → 0 as N → ∞ while ℓ > √ε/2, which proves the limit. With ε = 10⁻⁵ and N ≥ 2·10¹⁷: σ ≤ 10⁻⁶ and η ≤ 1.001·10⁻⁶. The ratio is
at most 1.38925 + 0.00633 + 0.0034 < 1.3990.   ∎

## 5. The computer check

`highdim.c` covers ρ in [0, 1], c in [0, 1] with 423 boxes. For each it bounds the four integrals from above with interval arithmetic, each operation widened outwards.
It relies on the C library's sine and cosine being accurate to a few units in the last place. The last sliver, u = 1 − t < δ = 5·10⁻⁵, is bounded by hand.
There 1 − φ = 2u² =: κ, and κ ≤ cos ω ≤ πκ/2, Λ²/N² ≤ 1/sin²ω, Λ² ≥ κ², N² ≥ 2ρ sin ω cos ω. This gives integrands of at most 64u² for P1, 10.1 for P2, and 60/0.49 for XA. XB has none there.

`attack.py` tests the proof in a different way. It builds the actual path on the actual surface for random pairs, hill-climbs to make it as long as possible, and checks
both claims of the Proposition. For ε from 10⁻² to 10⁻⁶ the path never entered K and never passed the allowed length.

Run both with `sh run_highdim.sh`.
