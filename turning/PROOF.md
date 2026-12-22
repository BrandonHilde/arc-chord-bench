# Proof: a round wall always wastes a fixed share of its edge bonus

Status: written 21 and 22 December 2026. The theorem is proved in Lean in a stronger form with explicit numbers
(`turning_bound` in `lean/CirclePacking/TurningTheorem.lean`): for every b ≥ 10,

    N(b) ≤ π b² / (2√3) + (π/2) b + 1 − ε (b − 10).

Sections 1–9 prove the theorem for large b with an unspecified constant. They were checked line by line by a second reader (an AI
model), who found one gap, now filled (the two cases under "Witness"). Section 11 says where the Lean proof takes another route,
and section 12 how it gets the explicit numbers. Not peer reviewed by a mathematician.

## Statement

`D_ρ` is the closed disk of radius ρ about O, `D = D_b`. `N(b)` is the largest number of points of D with
all mutual distances at least 2 (so N(b) unit circles fit in a circle of radius b + 1, and no more).

**Theorem.** There are constants C, b₀ such that for all b ≥ b₀

    N(b) ≤ π b² / (2√3) + (π/2 − ε) b + C,      ε = √3 (√3 − √2)(√2 − 1)(2 − √3) = 0.06110…

Oler's inequality is the same statement with ε = 0 and C = 1.

Notation. `d(x)` is the distance from the angle x to the nearest multiple of π/3, so 0 ≤ d ≤ π/6 and
d(x + y) ≤ d(x) + d(y), d(−x) = d(x). `K = (2/3)(2 + √3)`. O(1), O(1/b) are uniform as b → ∞. Take b large.

## 1. Set-up

Let X ⊂ D have n = N(b) points with mutual distances ≥ 2. X is maximal, so

(1) every point of D is at distance < 2 from some point of X.

Let H be the convex hull of X. If X ⊂ {z·u ≤ s} for a unit vector u and s ≤ b − 2, then bu is at distance ≥ 2
from X, against (1). So D_{b−2} ⊂ H. Fix a Delaunay triangulation of H with vertex set X. With h edges on ∂H
there are 2n − 2 − h triangles. R(Δ) is the circumradius. The open circumdisk of a triangle contains no point of X.

**Empty disks.** If an open disk B(c, R) with R ≥ 2 contains no point of X, then c ∉ D and

(2) |c| > b + R − 2.

Indeed c ∉ D by (1). The point z = bc/|c| is in D, some x ∈ X has |x − z| < 2, and R ≤ |x − c| < 2 + |c| − b.

## 2. Wall triangles

A *wall triangle* has R(Δ) ≥ 2. Its circumcentre c satisfies (2). With u = c/|c|, write the points of the
circle ∂B(c, R) by their angle ω from the direction −u. Such a point p lies in D exactly when

(3) cos ω ≥ cos ω_max := (|c|² + R² − b²) / (2|c|R),

and this is positive because |c| > b. So the vertices lie in an open half circle: Δ is obtuse, c lies strictly
beyond its longest edge, and c lies strictly on Δ's side of the other two edges (its *legs*). Any point p of
D ∩ B̄(c, R) has p·u ≥ |c| − R > b − 2, so Δ lies in the cap {z ∈ D : z·u > b − 2}.

Let e be the longest edge of a wall triangle Δ. If e is not on ∂H, let Δ₂ be the triangle across it. By the
Delaunay property the circumcentre of Δ₂ lies on the perpendicular bisector of e at c or farther from Δ. So
R(Δ₂) ≥ R(Δ) ≥ 2, Δ₂ is a wall triangle, and its circumcentre is on its own side of e, so e is a leg of Δ₂.
Longest edges get strictly longer along this chain, so it ends, at an edge of ∂H.

So the wall triangles form binary trees rooted at hull edges. Start from ∂H, positively oriented, and replace
the longest edge of each wall triangle by its two legs, repeatedly. Let Λ be the final list of oriented edges
(*leaves*), and Γ the closed curve they form. With k wall triangles, |Λ| = h + k =: h′. As chains,
Γ = ∂H − Σ ∂Δ over wall triangles. Each leaf has the outer side on its right.

**Witness.** Every leaf f = [x, y], ℓ = |x − y|, has a disk B(c, R), R ≥ 2, with no point of X inside,
x, y ∈ ∂B(c, R), c on the outer side of f.

- If f entered the list as a leg, when the longest edge of a wall triangle Δ was replaced, take the circumdisk of Δ. As Γ
  contains −∂Δ, Δ lies on the right of f, which is the outer side, and c is on Δ's side of its legs.
- Otherwise f is a hull edge that was never replaced (it may still be a leg of the triangle inside it). Let m be its midpoint, ν the outer normal, m + t₀ν the circumcentre of the
  triangle at f. For t ≥ t₀ the disk about m + tν through x, y has no point of X inside. If t₀ > 0 and that
  triangle has R ≥ 2, then it is a wall triangle, f is its longest edge, and f was replaced. So t₀ ≤ 0 or its radius is < 2.
  If ℓ ≥ 4, the radius is ≥ 2, so t₀ ≤ 0, and t = 0 gives an empty disk of radius ≥ 2 centred at m ∈ D, against (2).
  So ℓ < 4, and t = √(4 − ℓ²/4) > 0 has t ≥ t₀ and R = 2.

## 3. Leaves are never steeper than 60°

Let f = [x, y] be a leaf with witness (c, R), u = c/|c|, sin δ = ℓ/(2R) ≥ 1/R, and ω_m ≥ 0 the angle between −u
and the direction from c to the midpoint m of f. Both ends satisfy (3), so ω_m + δ ≤ ω_max.

**(a) ω_m ≤ π/3.** The right side of (3) increases with |c| when |c|² > R² − b², which holds. At |c| = b + R − 2 it is
1 − 2(b − 1)/(R(b + R − 2)) ≥ 1 − 2/R. So ω_m ≤ arccos(1 − 2v) − arcsin v with v = 1/R ∈ (0, 1/2]. The derivative
in v is 1/√(v(1 − v)) − 1/√((1 − v)(1 + v)) > 0, so the maximum is at v = 1/2: π/2 − π/6 = π/3.

**(b) O is strictly on the inner side of f.** Its signed distance to the line of f is |c| cos ω_m − R cos δ. If 2 ≤ R < 3
this is > b/2 − 3 > 0. If R ≥ 3, use |c| cos ω_m ≥ (|c|² + R² − b²)/(2R) ≥ b − 2b/R + R − 2 + 2/R, so it is at least
b − 2 − 2(b − 1)/R ≥ (b − 4)/3 > 0.

By (b) the angle ψ_f at O from x to y is in (0, π) for every leaf. Wall triangles lie in caps that miss O, and O is
inside H, so Γ winds once round O: **Σ ψ_f = 2π**. The polar angle strictly increases along Γ and its total is 2π, so Γ is a
simple closed curve, star-shaped about O. In particular no edge occurs in Λ twice, in either orientation. By the chain
identity its inside Q is the union of the triangles with R < 2 (call this set T′), and the triangle on the inner
side of each leaf is in T′. In particular ℓ_f < 4. Leaves lie in caps {z·u > b − 2}, so **D_{b−2} ⊂ Q**.

**(c) Tilt.** Let τ_f be the angle (absolute value) between f and the tangent direction at its midpoint m, that is, the
perpendicular to Om. Then τ_f ≤ ω_m + (angle between u and Om) ≤ π/3 + O(1/b). That angle is acute, as m·u > b − 2 > 0. It is at most arcsin(R/|m|), as |m − c| ≤ R, and
at most arccos(1 − 2/b), as m is in the cap. If R ≤ 36 the first is O(1/b), and (a) applies. If R > 36 then
ω_m ≤ arccos(17/18) < 20° and the second tends to 0.

## 4. The count

|T′| = 2n − 2 − h − k = 2n − 2 − h′. Put E = Σ_{T′} (area Δ − √3). For a leaf f = [x, y] put

    G_f = ½b²ψ_f − area(Oxy) + (√3/2) b ψ_f − √3.

The first two terms add up to area(D ∖ Q) over Λ, and Σψ_f = 2π, so π b² + √3 π b = Σ G_f + √3 h′ + √3 |T′| + E, that is

(4) **n = 1 + πb²/(2√3) + πb/2 − (Σ_f G_f + E)/(2√3).**   This is an identity.

## 5. Waste at the wall

Let Φ(ℓ, τ) = ½ ℓ cos τ (ℓ sin τ + √3) − √3. **G_f ≥ Φ(ℓ_f, τ_f) − O(1/b).**

Use coordinates with Om along the second axis: x = (x₁, b − p), y = (−y₁, b − q), w = x₁ + y₁ = ℓ cos τ. As m is the midpoint,
x₁ = y₁ = w/2 ∈ (0, 2]. Clearly p, q ≥ 0, and |x|, |y| > b − 2 gives (b − p)² > (b − 2)² − 4, so p, q < 3. Twice the area of Oxy is bw − x₁q − y₁p. And ψ = arctan(x₁/(b − p)) + arctan(y₁/(b − q)) with
arctan z ≥ z − z³/3 gives b²ψ ≥ bw + x₁p + y₁q − O(1/b). So the area part of G_f is ≥ ½w(p + q) − O(1/b), and
p + q ≥ |p − q| = ℓ sin τ.

Each leaf has w ≥ 2cos(π/3 + O(1/b)) ≥ 0.9 and bψ_f ≥ w − O(1/b), so h′ = O(b), and these errors add up to O(1).

**Wall inequality.** Let t(ℓ) = min(½, ¾ max(0, ℓ − 2√2)). For 2 ≤ ℓ ≤ 4 and 0 ≤ τ ≤ π/3,

(5) (2/π) ℓ d(τ) ≤ K (Φ(ℓ, τ) − t(ℓ)).

For ℓ = 2, Φ = sin 2τ + √3 cos τ − √3 is concave in τ, 0 at both ends and (3 − √3)/2 at τ = π/6, so
Φ ≥ (3(3 − √3)/π) d(τ) > 1.21 d(τ), and 4/(πK) < 0.52. For the ℓ-derivative of Φ − t − (2/(πK)) ℓ d(τ): as ℓ ≥ 2,
∂Φ/∂ℓ ≥ f(τ) := sin 2τ + (√3/2) cos τ, which is concave with f(0) = 0.866…, f(π/6) = 1.616…, f(π/3) = 1.299….
So f(τ) − 0.26 d(τ) ≥ 0.866 on [0, π/6] and ≥ 1.16 on [π/6, π/3], and t has slope at most 0.75. So the derivative is positive. ∎
If τ_f exceeds π/3 by O(1/b), (5) holds with an extra O(1/b).

## 6. Waste inside

For a triangle with sides a, b, c and opposite angles A, B, C let

    cost(Δ) = (1/π) [ (b + c − a) d(A) + (c + a − b) d(B) + (a + b − c) d(C) ].

**Interior lemma.** For a triangle with sides ≥ 2 and circumradius ≤ 2 let s(side) = +t(side) for the side opposite an
obtuse angle and −t(side) for every other side. Then

(6) cost(Δ) ≤ K (area Δ − √3 + Σ_sides s(side)).

Equality: the equilateral triangle of side 2 and the half-square (2√2, 2, 2). Proof: section 9.

**Sum.** Add (6) over T′ and (5) over Λ. An obtuse Δ ∈ T′ receives t(a) through its longest side a. Across that side is
either a leaf, which pays t(a) in (5), or a triangle of T′. In that triangle the angle opposite a is < π/2, because
opposite angles across a Delaunay edge add up to at most π, so it pays t(a) in (6). So every t received is paid, and

(7) Σ_{T′} cost(Δ) + Σ_Λ (2/π) ℓ_f d(τ_f) ≤ K (E + Σ_f G_f) + O(1).

## 7. The turning argument

Measure lines by dμ = dt dα (distance t from O, direction α ∈ [0, π)). The lines meeting a segment of length ℓ have
measure 2ℓ. The lines meeting both sides b and c of a triangle have measure b + c − a.

Take a line L at distance |t| < b − 2 from O, through no point of X. It meets D_{b−2} ⊂ Q. Let I be the component of
L ∩ Q that contains L ∩ D_{b−2}. Its ends z₁, z₂ are on leaves f₁, f₂, with b − 2 < |z_i| ≤ b, and in between L
passes through triangles of T′ only. Follow edge directions modulo π/3. Passing through a triangle by the two sides
at its angle A changes the direction by A, up to sign and π, so by d(A) at most, modulo π/3. At z_i the
direction of f_i differs from the tangent direction at z_i by d(τ_{f_i}) + O(1/b) modulo π/3. So

    d(angle z₁Oz₂) ≤ d(τ_{f₁}) + d(τ_{f₂}) + O(1/b) + Σ d(A) over the triangles and angles crossed.

Integrate over L and divide by π. On the right each leaf contributes at most (2/π)ℓ_f (d(τ_f) + O(1/b)) and each
triangle at most cost(Δ).

On the left, if L leaves D at points with polar angles π − 2φ apart, where t = b sin φ, replacing z₁, z₂ by those points
costs at most 2(arcsin(t/(b − 2)) − arcsin(t/b)), whose integral over |t| < b − 2 is O(1). The lines with
b − 2 ≤ |t| ≤ b contribute O(1). So the left side is Jb − O(1) with

    J = ∫_{−π/2}^{π/2} d(2φ) cos φ dφ = 4(√6 + √2 − √3 − 2) = 4(√3 − √2)(√2 − 1) = 0.5266…

(Integrate by parts: d(2φ) has slope ±2 on alternate intervals of length π/12.) So

(8) Jb ≤ Σ_{T′} cost(Δ) + Σ_Λ (2/π) ℓ_f d(τ_f) + O(1).

## 8. End of proof

By (7) and (8), E + Σ G_f ≥ (J/K) b − O(1). Put this in (4):

    n ≤ πb²/(2√3) + (π/2 − J/(2√3 K)) b + O(1),   J/(2√3 K) = √3(√3 − √2)(√2 − 1)(2 − √3) = ε.  ∎

## 9. Proof of the interior lemma

In Lean this is `interior_lemma` (`lean/CirclePacking/TurningInterior.lean`). An independent check by interval arithmetic, written
before this proof was found, is in `interior_lemma.py`.

Let A ≥ B ≥ C be opposite a ≥ b ≥ c. Sides ≥ 2 and circumradius ≤ 2 give sin C ≥ 1/2, so C ≥ π/6; the upper bound on the
circumradius is used only for this. Put q = 1/(πK), so q·π/6 = (2 − √3)/4 ≈ 0.067, and P = π·cost. We must show
√3 + qP ≤ area + (t(a) if A > π/2, else −t(a)) − t(b) − t(c).

**Step 1: c = 2, compared with the isosceles triangle.** Now the area is b sin A. Let a₀ = 4 sin(A/2), the longest side of the
triangle with sides 2, 2 and top angle A. Two facts: a₀ ≤ a if A ≥ π/2, and a ≤ a₀ + (b − 2) cos C, because
a = b cos C + 2 cos B and cos B + cos C ≤ 2 sin(A/2).

*Isosceles, A ≤ π/2.* √3 + 4q(A − π/3) ≤ 2 sin A: the sine is concave, and both ends A = π/3, π/2 are equalities.
*Isosceles, A ≥ π/2.* With x = (A − π/2)/(π/6), concavity gives 2 sin A ≥ 2(1 − x) + √3x, and the claim reduces to
t(a₀) ≥ (2 − √3) a₀ x/2, which follows from 2√2 + (2√3 − 2√2)x ≤ a₀ ≤ 2√3.

*Obtuse.* Here B ≤ π/3, and P ≤ P₀ + 2(b − 2)(π/3 − C), where P₀ belongs to the isosceles triangle. So the slack is at least
(b − 2)(sin A − (2 − √3)/2 − 0.335) ≥ 0, using sin A ≥ √3/2 and t(b) ≤ 0.335(b − 2).

*Sharp, B ≤ π/3.* The terms cancel exactly: P = 4(A − π/3) + 2(b − 2)(π/3 − C). If b ≤ 2√2 the slack is at least
(b − 2)(√3/2 − (2 − √3)/2 − (3/4)(√3/2)) ≥ 0. If b ≥ 2√2, then b cos A ≤ 1 as a ≥ b, so the area is ≥ b − 0.183, and
t(a) ≤ 1/2 is enough.

*Sharp, B ≥ π/3.* P = 2b(A − π/3) + 2a(B − π/3) ≤ 2a(π/3 − C), and the area is a sin B ≥ (√3/2)a. If a ≤ 2√2, use
a sin C = 2 sin A ≥ √3 and sin C ≤ √3/2 − 0.45(π/3 − C). If a ≥ 2√2 ≥ b, it is linear in a. If b ≥ 2√2, use area ≥ b − 0.183
and a − b ≤ 0.708, splitting at b = 3.1.

**Step 2: any c.** Write c = 2(1 + e), e ≥ 0. Step 1 also gives qP + (3/4)(a + b) ≤ 2·area at c = 2 in the sharp case, and the same
without a in the obtuse case. Scaling by 1 + e multiplies the area by 1 + 2e + e², P by 1 + e, and raises t(a) and t(b) by at most
(3/4)ea and (3/4)eb. The part 2e·area pays for these, and e²·area ≥ √3e² ≥ t(2 + 2e) pays for the shortest side. ∎

## 10. What this does not show

- The constant ε is not the best possible. In the test packings the true waste is many times larger than the proof needs.
- The explicit version beats Oler's inequality for every b > 10, that is, for every n ≥ 108. Below that it says nothing new.
- It is an upper bound on how many circles fit. It does not produce packings.

## 11. Where the Lean proof differs

The Lean proof avoids triangulating the hull and planar topology altogether.

- **Only the good triangles (instead of section 2).** Take all triangles with corners in X whose circumcircle has radius less than 2 and no
  point of X inside. Roll a circle over a side of such a triangle: either it meets a third point while its radius is below 2, and there is a
  good triangle on the other side, or the disk of radius exactly 2 is empty (`roll`). In the second case call the side a *leaf*. So every
  witness disk has R = 2, the cases of large R in section 3 disappear, and flat triangles never come up. That no point of X lies behind a
  leaf is a separate lemma (`Leaf.front`).
- **The count from angles (instead of section 4).** Σψ_f = 2π holds because the angles seen from O add up to 0 or 2π for each good triangle,
  sides used in both directions cancel, and at most one good triangle contains O (`turn`). In the same way the angles of the good triangles
  at a point v ∈ X add up to a full turn, less an amount given by the leaves that end at v (`angle_at`). Adding this up over X gives
  the number of triangles (`count`), without Euler's formula.
- **One direction at a time (instead of the measure on lines in section 7).** Fix a direction. For each side, integrate over the parallel lines
  that cross it the misalignment d(side direction − reference direction), with a sign for the sense of the crossing. Opposite sides
  cancel, so the sum over the triangles equals the sum over the leaves. The reference direction is the same all along a line, so the
  triangles have no error term. This handles lines that leave and enter Q several times. Section 12 has the details.
- **General position.** No four points on a circle and no two in line with O is arranged by stretching X slightly, moving the points, adding
  points while possible, and shrinking (`perturb`, `fill`, `good_bound`). The bound for X follows in the limit.

## 12. The explicit bound

**Theorem.** For b ≥ 10, N(b) ≤ πb²/(2√3) + (π/2) b + 1 − ε (b − 10).

The identity (4), the interior lemma (6) and the passing of t across long sides have no error terms. The errors in sections 5 and 7
come from the wall. Here they are all collected in the leaves, and paid there.

**Reference direction.** Let L be a line with direction angle α + π/2 at offset t from O. Compare every side that L crosses with the direction
of the wall at the point where L leaves D_b, which is α + π/2 + arccos(t/b). For a leaf f from p to q put

    Ψ_f(α) = ∫ d(direction of f − α − π/2 − arccos(t/b)) dt,   t running from the offset of p to that of q.

Define the same for every side of a good triangle. Reversing a side changes the sign. Where L crosses two sides of a triangle, the two values of d
differ by at most d of the angle between those sides, as the reference is the same for both. So for each α, Σ_f Ψ_f(α) is at most the sum
over the triangles of the lines crossed times d(angle crossed) (`tri_bound`, `direction`). Integrating over α from 0 to 2π,

(9) Σ_f ∫₀^{2π} Ψ_f(α) dα ≤ 2π Σ_{T′} cost(Δ)   (`average`).

**One place of a leaf** (`round_bound`). At a point z of f with |z| = rb, where f is tilted by τ against the tangent direction, the
integral over α of the integrand of Ψ_f, per unit of length, is at least

(10) cos τ (J − 4(1/r − 1)) − 4 d(τ).

For r = 1 and τ = 0 it is exactly J. The tilt changes d by at most d(τ), and ∫|sin| = 4. The component of f across the wall
contributes 0 by symmetry. Moving z inwards changes the reference direction by |arccos(r cos x) − arccos(cos x)|, and the integral of this
times |sin x| is at most 4(1/r − 1) (`gap`).

**Along the leaf** (`leaf_main`). Let ψ be the angle of f seen from O and N twice the area of Opq. Along f, cos τ ds = |z| dθ, where θ is the
polar angle. So the first part of (10) adds up to Jbψ − (J + 4)∫(b − |z|)dθ. Since |z| ≥ b − 2, we have b − |z| ≤ (b² − |z|²)/(2(b − 1)), and
∫(b² − |z|²)dθ = b²ψ − N. Hence

(11) ∫₀^{2π} Ψ_f(α) dα ≥ Jbψ − (J + 4)(b²ψ − N)/(2(b − 1)) − 4∫_f d(τ) ds.

The middle term is a small multiple, about 1/b, of the area between the leaf and the wall, which is part of G_f.

**The cost of a leaf** (`Leaf.cost`). For b ≥ 10 and every leaf,

(12) Jbψ − 2πK (G_f − t(ℓ)) − 10Jψ ≤ ∫₀^{2π} Ψ_f(α) dα,   G_f = ½(b²ψ − N) + (√3/2) bψ − √3.

By (11) it is enough to bound 4∫_f d(τ) ds + (J + 4)(b²ψ − N)/(2(b − 1)) by 2πK(G_f − t(ℓ)) + 10Jψ. Let μ be the distance from O to the middle
of f, and w and u the parts of f along and across the tangent direction there, so w² + u² = ℓ². Then ψ = arctan(wμ/(μ² − ℓ²/4)) and
μ² + uμ + ℓ²/4 ≤ b², because both ends are in D. Here μ ≥ b − 2 ≥ 8. Put q = 1/μ.

- *Tilt at the middle at most 60°* (`flat_num`). At the fraction x of f the tilt differs from that at the middle by at most
  |x − ½| N/(b − 2)², which adds at most ℓN/(b − 2)² in all. The main part is the wall inequality (5). What is left is of order q. Twice the area behind the leaf,
  b²ψ − N, is at least uw + ℓ²wq/16, where uw is what a straight wall gives. This and 10Jψ pay for the rest.
- *Tilt above 60°* (`steep_num`). The empty disk of radius 2 behind the leaf gives uμ ≤ √3 wμ + 2 (`steep_le`). So the tilt exceeds 60° by O(q) only, both sides of (12) are small, and one
  has to compare the terms of order q. Use d(τ) ≤ |tan τ − √3|/(1 + √3 tan τ), whose integral along f is elementary (`steep_at`, `steep_int`).
  With s = (u − √3w)/2 = σq, 0 ≤ σ ≤ 1, and ℓ = 2 + O(k), everything becomes a polynomial inequality in q ≤ 1/8, σ and k ≥ 0
  (`st_coord` to `st_sum`).

**Sum.** Add (12) over the leaves. As Σψ = 2π, the left side is 2πJ(b − 10) − 2πK Σ(G_f − t(ℓ_f)). With (9) and (6), and the t's paid as in
section 6,

    J(b − 10) ≤ K (E + Σ_f G_f).

Put this in (4), with J/(2√3 K) = ε. This proves the bound for sets in general position to which no point can be added, and section 11
says how the general case follows. ∎

**Every b ≥ 0** (`turning_bound_all`). For b < 10 comparing areas gives n ≤ (b + 1)² ≤ πb²/(2√3) + (π/2 − ε) b + 16. For b ≥ 10 the
theorem is stronger than this.
