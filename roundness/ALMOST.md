# In high dimension the best possible worst ratio is between 1.2624 and 1.27

For a closed convex surface, take the largest (distance along the surface) ÷ (straight distance) over all pairs of points. [`LOWER.md`](LOWER.md) proves that this is more than
(1 + π/4)/√2 = 1.26246… in every dimension. This page gives surfaces for which it is **below 1.27**. So the smallest possible value over all dimensions is known up to 0.008.

**Theorem.** Let R = 10⁹ and N ≥ 10³¹. Let C be the set of points of R^N with all coordinates ≤ 0 and |x| ≤ R, and let K be the set of points at distance ≤ 1 from C.
K is a convex body. Any two different points p, q of its surface S are joined by a curve on S of length less than 1.27·|p − q|.

In words: take the corner where all coordinate walls meet, in very many dimensions, and round it with a ball of radius 1.

**Status.** The proof is the text below plus a finite check by computer (`rules_check.c`). The check uses ordinary double precision, not interval arithmetic. Rounding there is
below about 10⁻⁷, and the margin is about 10⁻³. It is not in Lean, and no mathematician has reviewed it.
Two separate AI reviews found no error that matters: one checked the proof line by line, and one rebuilt the computer check with a different method and got 1.2683 where our program gives 1.2687. Their small corrections are included.

Notation: x₊ and x₋ are the positive and negative parts of x, so x = x₊ + x₋. For p, q on S put h = |p − q| and H = h². d(x) is the distance from x to C. S is the set d = 1.

## 1. Three general facts

**Distance.** d(x)² = |x₊|² + (|x₋| − R)₊². Also, for every unit vector w with all coordinates ≤ 0: d(x)² ≥ |x₊|² + (x·w − R)₊².

*Proof.* Let s = (x·w − R)₊ and v = x₊ + s·w. All y in C have y·v ≤ sR. So d(x) ≥ (x·v − sR)/|v| ≥ (|x₊|² + s²)/|v|, and |v|² ≤ |x₊|² + s² because x₊·w ≤ 0. This is the second claim. With w = x₋/|x₋| it gives
"≥" in the first. The point x₋·min(1, R/|x₋|) of C gives "≤". ∎

**Pushing out.** Let Z be a curve from p to q with d ≥ √(1 − δ) on it, 0 ≤ δ < 1. Then S has a curve from p to q of length at most length(Z)/√(1 − δ).

*Proof.* Let c(x) be the point of C nearest to x, n = (x − c)/d the unit direction, and Φ(x) = c + n. The point of C nearest to c + n is again c, so Φ(x) is on S. If x is on S, then Φ(x) = x. For two points x, x′ write Δc = c − c′, Δn = n − n′. Since n and n′ are outer normals of C, Δc·n ≥ 0 ≥ Δc·n′.
So |Δc·(n + n′)| ≤ Δc·Δn. With x − x′ = Δc + ½(d + d′)Δn + ½(d − d′)(n + n′), where the last two terms are orthogonal, and m = min(d, d′, 1):

    |x − x′|² ≥ |Δc|² + 2 min(d, d′) Δc·Δn + min(d, d′)²|Δn|² ≥ m²|Δc + Δn|² = m²|Φ(x) − Φ(x′)|²,

because Δc·Δn ≥ 0 and m² ≤ min(d, d′). On Z, m ≥ √(1 − δ). ∎

**An unused coordinate.** For p, q on S there is an index j with |p_j|, |q_j| ≤ η = 10⁻⁶, since |p|, |q| ≤ R + 1 and N > 2(R + 1)²/η². Fix it.

## 2. Close pairs: H ≤ 2.1

d(x)² − |x|² is the least of the functions |y|² − 2x·y over y in C, so it is concave. Along the straight line from p to q this gives d² ≥ 1 − H·t(1 − t). Pushing out, piece by piece, gives length at most

    ∫₀¹ h dt/√(1 − H t(1 − t)) = ln((2 + h)/(2 − h)).

Divided by h this increases with h, and at H = 2.1 it is 1.2659.

## 3. Far pairs: H ≥ 136

Let p = a + n and q = b + m with a, b in C the nearest points and n, m unit. Let e be the unit vector of the unused coordinate. Go from a + n to a + e along the unit circle around a, straight to b + e, and along the
unit circle around b to b + m. Here |n_j| = |p_j − a_j| ≤ η, so the angle between n and e is at most π/2 + 2η, and the length is at most π/2 + |a − b| + π/2 plus an error below 10⁻⁵. Also |a − b| ≤ h.
For ν = cos θ·n + sin θ·e all y in C have y·ν ≤ a·ν + sin θ·|a_j|, and |ν| = 1 up to η, so d ≥ 1 − 10⁻⁵ on the circles. On the straight part coordinate j is at least 1 − η, so d ≥ 1 − η there. The ratio is at most 1 + π/√136 = 1.26939 plus an error below 10⁻⁴.

## 4. Middle pairs: 2.1 ≤ H ≤ 136

**Rules.** A rule belongs to a range H₁ ≤ H ≤ H₂. It consists of a number c ≥ 1 and functions of the time t from 0 to 1, all ≥ 0: Y ≤ 1, G, C, which are symmetric (t ↔ 1 − t) and 0 at the ends, and A with A(0) = 1, A(1) = 0. For numbers p, q, not both ≤ 0, the *floor* is

    F(t; p, q) = A(t) p₊² + A(1−t) q₊² + G(t) p₊q₊ − C(t)(p − q)².

`rules.txt` has 14 rules for ranges that cover 2.1 to 136. The program proves for each rule, with numbers a ≥ 0 and δ that it computes:

- (R1) A(t) + A(1−t) − C(t)H₂ + Y(t)² ≥ 1 at every grid time.
- (R2) For all p, q, not both ≤ 0, there is a curve x(t) from p to q with ∫x′² ≤ a(p₊² + q₊²) + c(p − q)² that stays above the floor, x₊² ≥ F, up to a loss. The losses of all coordinates of a pair of points in S, plus the loss of Y between grid times, add up to at most δ.
- (R3) √((c + (2a + ∫Y′²)/H₁)/(1 − δ)) ≤ 1.2687.

Sections 5 and 6 explain how. If p, q ≤ 0, take x(t) linear. Then ∫x′² = (p − q)² ≤ c(p − q)².

**The curve in space, when |p₋| ≤ R/2.** Let every coordinate i ≠ j follow its curve xᵢ from pᵢ to qᵢ, and let coordinate j be Y(t) plus the linear function from p_j to q_j. Nothing gets near |x₋| = R, because the curve has length below 20. Since Σpᵢ₊² = Σqᵢ₊² = 1,
G ≥ 0, C ≥ 0 and Σ(pᵢ − qᵢ)² ≤ H, the floors add up to at least A(t) + A(1−t) − C(t)H, up to the unused coordinate. So by (R1) and (R2), d² ≥ 1 − δ − 10⁻⁵. The energy is at most 2a + cH + ∫Y′² + 10⁻⁴, and length² ≤ energy. Pushing out and (R3) give the bound:
(2a + ∫Y′²)/H is largest at H = H₁.

**The curve when |p₋| > R/2.** Now the outer edge |x₋| = R can matter. Treat r = |x₋| − R as one more coordinate. Put r_p = |p₋| − R, r_q = |q₋| − R and w = p₋/|p₋|. Then Σpᵢ₊² + (r_p)₊² = 1, and the same for q. Let r(t) be the rule's curve from r_p to r_q, ℓ(t) the linear function
from r_p to r_q, and Z the curve above plus (r(t) − ℓ(t))·w. It runs from p to q. The vector w is almost independent of the other curves:

- wᵢ ≠ 0 and qᵢ > 0 only if |pᵢ| ≤ |pᵢ − qᵢ|. So on the coordinates with a positive end, w has length at most h/|p₋| ≤ 2h/R.
- |p₋|·w = p₋ and q₋ is within h of p₋, so |q₋| − q₋·w ≤ h²/|q₋|, and |q₊·w| ≤ 2h/R. Hence p·w − R = r_p and |q·w − R − r_q| ≤ 1000/R.

The positive parts of all curves here, their distances from the straight motion (xᵢ − linear, and r − ℓ), and the root of the energy are all below 20. If r_p, r_q ≤ 0, then r = ℓ. The small numbers above multiply only such
quantities, so replacing them by 0 changes everything below by at most 10⁵/R = 10⁻⁴. With the second form of the distance fact:

- *Outside:* Z·w − R = r(t) up to that error, so d(Z)² ≥ Σ xᵢ₊² + r₊² − error ≥ 1 − δ − error, as before, with the coordinate r included in the sums. The sum of (p − q)² over the coordinates that have a floor is at most H + error, see the next line.
- *Energy:* In direction w the curve moves like r instead of ℓ. So the energy is Σ∫xᵢ′² + ∫r′² − (r_p − r_q)² + ∫Y′² + error. Let J be the set of coordinates with pᵢ, qᵢ ≤ 0. The negative parts on the other coordinates have length at most h, so |r_p − r_q|² ≤ Σ_J (pᵢ − qᵢ)² + error. Since c ≥ 1,

      c Σ_{not J}(pᵢ − qᵢ)² + Σ_J (pᵢ − qᵢ)² + (c − 1)(r_p − r_q)² ≤ cH + error,

  and the energy is at most 2a + cH + ∫Y′² + error.

The rest is as before. The error changes the ratio by less than 10⁻³, and 1.2687 + 0.001 < 1.27. ∎

## 5. How (R2) is checked for every direction

By scaling and by symmetry (swap p and q, reverse the time) it is enough to take p = 1 and q = −b with b ≥ 0, or q = v with 0 ≤ v ≤ 1. For a given floor, the curve of least energy that is above √F at the grid times is the upper hull of the points
(0, p), (t_k, √F(t_k)) where F(t_k) > 0, and (1, q).

- **q = −b, b from 0 to 10⁶.** The floor A − C(1+b)² goes down when b grows. For b between b₁ and b₂, use the floor of b₁ and mix the curves for b₁ and b₂ linearly. Energy is convex, so it is at most the mix of the two energies. c(1+b)² is above its own chord minus c(b₂ − b₁)²/4. So it is enough
  that E(b_i) + c(b₂ − b₁)²/4 ≤ a + c(1 + b_i)² for both ends.
- **b > 10⁶.** Let t₀ be the time after which the floor of b₀ = 10⁶ is ≤ 0. Take the curve of b₀ and subtract (b − b₀)(t − t₀)₊/(1 − t₀). Then √E ≤ √E(b₀) + (b − b₀)/√(1 − t₀) ≤ √c·(1 + b), if E(b₀) ≤ c(1 + b₀)² and 1/(1 − t₀) ≤ c. Both are checked.
- **q = v.** Now mix the squares u = x² of the curves for v₁ and v₂, so that v² is mixed linearly. The energy ∫u′²/(4u) is convex in u. The only terms not linear in v² are those with v itself, and v is above its mix by at most g = (v₂ − v₁)²/(4(v₁ + v₂)). This costs 2cg in the energy and (G + 2C)g in the floor. Both are included.

## 6. The loss between grid times

Between two grid times A, G, C and Y are linear by definition, so the floor F of each coordinate is linear. Take first a curve x that is linear there, as every upper hull and every linear mix of two hulls is. If F goes from F₀ to F₁, then x₊² ≥ min(F₀₊, F₁₊) in between, unless x crosses 0, and then F₁ ≤ 0 (or F₀ ≤ 0). In all cases x₊² ≥ F₊ − |F₁ − F₀|. Summed over all coordinates this is at most
|ΔA(t)| + |ΔA(1−t)| + |ΔG| + |ΔC|·H₂. For q = v the squares of two hulls are mixed. Then the estimate holds for each hull and can be mixed too. The mix of (1 − v₁)² and (1 − v₂)² is at most (1 − v)² + 2g, which costs at most
4g·|ΔC| more. And Y² is above its chord minus (ΔY)²/4. With 32768 time steps the total loss δ is at most 0.0064.

## Checks

| Test | Should be | Was |
|---|---|---|
| `rules_check` on `rules.txt` | below 1.27 | all 14 rules hold, 1.2687; far pairs 1.2694 |
| A range missing, a smaller c, a lower Y, or damaged input | not proved | not proved |
| `rules_attack.py`: about 20,000 random and hard pairs on the real body (R = 10⁷), half of them at the outer edge; separate code builds the curve, checks that it is outside, pushes it out and measures it | below 1.27 | largest 1.2653 |
| A second attack with other code, 1.7 million curves, searching for the worst pair | below 1.27 | largest 1.2654 |
| Shortest curve for the pair (1, −1.0475) and (−1.0475, 1), all other coordinates 0, by formula | below 1.27, above 1.2624 | 1.2641 |

The last line means that this shape cannot do much better than 1.2641: replacing the other coordinates z by the single number |z₊| makes no curve longer, and the shortest curve in the remaining three dimensions goes along a cylinder by an angle φ₁, over
the unit sphere, and along a second cylinder by an angle φ₂. Its length is the least value of √(b² + φ₁²) + √(b² + φ₂²) + arccos(sin φ₁ sin φ₂), which we computed numerically. In all our searches the worst pairs were of this kind:
one coordinate goes from +1 to about −1.05 while another goes from −1.05 to +1.

Run it with

    cc -O3 -o rules_check rules_check.c -lm && ./rules_check rules.txt        # about 10 seconds
    ../.venv/bin/python rules_attack.py rules.txt 1 45                        # needs numpy; seed, seconds
