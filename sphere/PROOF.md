# Points on a sphere: curvature costs a fixed share of √N

Status: written 22 December 2026 by an AI model (Claude). A second AI model re-derived every step. It found one false sentence, in section 2, now
repaired (the case of two triangles in one plane). Not reviewed by a mathematician. The theorem is also
proved in Lean, with 12 in place of 3.6 (`sphere_bound` in `lean/CirclePacking/SphereGeneral.lean`). The Lean proof follows the steps below, except that it
bounds the area of the faces by the volume of the ball instead of the area of the sphere. The constant 3.6 itself is on paper only.

## Statement

S is the sphere of radius R about 0 in space. X ⊂ S is a finite set whose points have mutual straight-line distances at least 2, and N = |X|.

**Theorem.** For R ≥ √2,

    N ≤ (2π/√3) R² − c R + 3.6,      c = 3π(2 − √3)/√69 ≈ 0.30402

In terms of the unit sphere with least straight-line distance δ = 2/R this reads N ≤ (8π/√3)/δ² − 2c/δ + 3.6.

The main term is the density of the honeycomb. The bound of L. Fejes Tóth (1943) has the same main term, no term in R, and a different
constant: N ≤ (2π/√3)R² − 1.02… + O(1/R²). So for small R his bound is the stronger one, and the theorem is stronger from R = 15.3 on, that is from
N = 839 on.

Notation. d(x) is the distance from the angle x to the nearest multiple of π/3. So d is even, has period π/3, d(x + y) ≤ d(x) + d(y), and
0 ≤ d ≤ π/6. K = (2/3)(2 + √3). t(ℓ) = min(½, ¾ max(0, ℓ − 2√2)).

## 0. Set-up

Adding points only helps, so let X be maximal. Then every point of S is at distance < 2 from some point of X. Let Q be the convex hull of X.

- 0 is in the interior of Q. Otherwise some open half space {p·n > 0} contains no point of X, and Rn has distance ≥ √2 R ≥ 2 from all of X.
- Every point of X is a vertex of Q. Cut the faces of Q into triangles by diagonals. Q is a convex polyhedron, so by Euler's formula there are F = 2N − 4 triangles.
- Let f be one of them, in the plane {p·n = h}, with n the outer unit normal, so h > 0. No point of X is beyond this plane. The point Rn of S has the same
  distance D to the three corners, and all other points of X are at least as far from it. So D < 2. The foot hn is the circumcentre of f. So the
  circumradius of f is at most D < 2. The sides of f are at least 2.

## 1. The price of a triangle

For a triangle f with angles A, B, C opposite the sides a, b, c put

    cost(f) = (1/π)[(b + c − a) d(A) + (c + a − b) d(B) + (a + b − c) d(C)].

**Interior lemma** (`interior_lemma` in `lean/CirclePacking/TurningInterior.lean`; proof in `../turning/PROOF.md`, section 9). If the sides are at least 2
and the circumradius is at most 2, then

    cost(f) ≤ K (area f − √3 + Σ_sides s(side)),

where s = +t(side) for the side opposite an angle > π/2 and s = −t(side) for every other side.

(The Lean statement asks for A ≥ B ≥ C ≥ π/6 instead of the circumradius. This follows: sin C = c/(2 · circumradius) ≥ ½. All angles are then between π/6 and 2π/3.)

## 2. The t's cancel

Let two triangles f, f′ share the side xy, with opposite angles A, A′. *They are not both > π/2.*

If f and f′ lie in one plane, their corners are on one circle, with the third corners on opposite sides of xy, so A + A′ = π.

Otherwise xy is an edge of Q, and they are not even both ≥ π/2. Let m be the midpoint of xy, so m ≠ 0. Let e be the unit
vector in the plane of f, perpendicular to xy, pointing from m to the side of the third corner, and e′ the same for f′. The circumcentre hn of f has
(hn)·e = 0, as n ⊥ e. So its distance from the line xy, counted towards the third corner, is −m·e, and A ≥ π/2 exactly if m·e ≥ 0. The same holds for f′.
Now 0 ∈ Q and Q lies in the wedge at the edge xy, so −m = αe + βe′ + γ(y − x) with α, β ≥ 0. Multiply by m, which is perpendicular to y − x:
−|m|² = α m·e + β m·e′. If both products were ≥ 0, this would be a contradiction.

So when a side has s = +t in one triangle, it has s = −t in the other. The sum of all s is ≤ 0, and

(1) Σ_f cost(f) ≤ K (area ∂Q − √3 F) ≤ K (4πR² − √3 (2N − 4)).

The surface of a convex body inside a ball is at most that of the ball.

## 3. Turning around any set of points

For x ∈ X let κ_x = 2π − (sum of the angles at x of the triangles that meet there). This is the curvature of ∂Q at x.

**Lemma.** Let C ⊂ X be any subset, and Φ = Σ_{x∈C} κ_x. A triangle is *cut* if it has corners in C and corners outside. It then has a *lone* corner, the one that is on
one side alone. Let A_f be the angle there. Then d(Φ) ≤ Σ_{f cut} d(A_f).

Proof. Add up all angles at points of C. A triangle with all corners in C contributes π. A cut triangle contributes A_f if its lone corner is in C, and π − A_f if not. So
Φ is a sum of terms ±A_f plus a whole multiple of π, and π is a multiple of the period π/3. ∎

## 4. The curvature inside a circle

κ_x is the area, on the unit sphere, of the set V_x of unit vectors n for which n·x = max over X of n·y. (V_x is a spherical polygon whose corners are the normals
of the faces at x. Its exterior angles are the angles of these faces at x, so Girard's formula gives its area 2π − Σ angles.) The V_x cover the unit sphere without
overlap. So κ_x ≥ 0, Σ_x κ_x = 4π. As X is maximal, for n ∈ V_x the point Rn has distance < 2 from x, so the angle between n and x is less than ε := 2 arcsin(1/R).

For a unit vector m and 0 < ρ < π/2 let C_m be the set of x ∈ X whose angle with m is less than ρ. Then the V_x, x ∈ C_m, lie in the cap of radius ρ + ε about m, so

(2) Φ_m := Σ_{x∈C_m} κ_x ≤ 2π(1 − cos(ρ + ε)).

Let ρ₁ = arccos(11/12), so that 2π(1 − cos ρ₁) = π/6, and take ρ = ρ₁ − ε. Suppose that this is positive, that is, R > √24 = 4.89…. Then 0 ≤ Φ_m ≤ π/6 and so
d(Φ_m) = Φ_m. Average over m, uniformly on the unit sphere. Each x is in C_m with probability (1 − cos ρ)/2. So

(3) E d(Φ_m) = E Φ_m = 4π · (1 − cos ρ)/2 = 2π(1 − cos ρ).

## 5. The average on the other side

Let P(a) be the probability that exactly one of two points of S at distance a is in the cap of radius ρ about a random m. It depends only on a. **For ρ ≤ π/4,**

(4) P(a) ≤ a sin ρ / (πR).

Proof. Let the two points have the directions of angles ±γ in a plane, sin γ = a/(2R). Write m = (u, √(1 − u²)(cos φ, sin φ)) with u along the normal of that plane. Then u is uniform on
[−1, 1] and φ is uniform on the circle. For |u| < sin ρ the condition on φ for the first point is to be in an arc of half width β(u) = arccos(cos ρ/√(1 − u²)) about γ, and for the second the same about −γ. For |u| ≥ sin ρ
it cannot hold. Exactly one of them holds for a set of φ of length 4 min(γ, β(u)). So P = (2/π)∫₀^{sin ρ} min(γ, β(u)) du. The derivative with respect to γ is (2/π) times the length of {u ∈ [0, sin ρ] : β(u) > γ}, which is
√(1 − cos²ρ/cos²γ) = √(sin²ρ − cos²ρ tan²γ) (and 0 when this is not real). As da = 2R cos γ dγ, with T = tan²γ,

    dP/da = (1/(πR)) √((1 + T)(sin²ρ − T cos²ρ)) ≤ sin ρ/(πR),

because (1 + T)(sin²ρ − T cos²ρ) = sin²ρ − T(cos²ρ − sin²ρ) − T² cos²ρ and cos ρ ≥ sin ρ. As P(0) = 0, (4) follows. ∎

A triangle f with sides a, b, c is cut by C_m so that the corner at A is alone with probability (P(b) + P(c) − P(a))/2, since a cut triangle has exactly two cut sides. So

    E Σ_{f cut} d(A_f) = Σ_f ½ [ (P(b) + P(c) − P(a)) d(A) + (P(c) + P(a) − P(b)) d(B) + (P(a) + P(b) − P(c)) d(C) ]
                       = Σ_f ½ [ P(a)(d(B) + d(C) − d(A)) + P(b)(d(C) + d(A) − d(B)) + P(c)(d(A) + d(B) − d(C)) ].

As A + B + C = π, a multiple of π/3, d(A) = d(B + C) ≤ d(B) + d(C), and the same for B and C. **So all three brackets are ≥ 0, and (4) can be used in each.** The result is

(5) E Σ_{f cut} d(A_f) ≤ Σ_f (sin ρ/(2πR)) · π cost(f) = (sin ρ/(2R)) Σ_f cost(f).

## 6. End of proof

The lemma of section 3 for C = C_m, with (3) and (5): 2π(1 − cos ρ) ≤ (sin ρ/(2R)) Σ cost(f), that is

(6) Σ_f cost(f) ≥ 4πR tan(ρ/2),  ρ = ρ₁ − 2 arcsin(1/R).

With (1), √3 (2N − 4) ≤ 4πR² − (4π/K) R tan(ρ/2), so

(7) N ≤ 2 + (2π/√3) R² − (2π/(√3 K)) R tan(ρ₁/2 − arcsin(1/R)).

Now tan(ρ₁/2) = sin ρ₁/(1 + cos ρ₁) = 1/√23 =: τ, and with v = tan arcsin(1/R) = 1/√(R² − 1), tan(ρ₁/2 − arcsin(1/R)) = (τ − v)/(1 + τv) ≥ τ − (1 + τ²)v.
The coefficient of −R is 2πτ/(√3 K) = 3π(2 − √3)/√69 = c. As 5.1 > √24, this can be used for R ≥ 5.1. The rest is at most 2 + (2π/(√3K))(24/23) R/√(R² − 1) = 2 + 1.5214… · R/√(R² − 1), which is below 3.56 for R ≥ 5.1.

For √2 ≤ R ≤ 5.1, (1) with cost ≥ 0 gives N ≤ 2 + (2π/√3)R², and cR ≤ 1.56. This proves the theorem. ∎

## Remarks

- For every circle of fixed angular radius ρ the same argument gives Σ cost ≥ 2R d(2π(1 − cos ρ))/sin ρ − O(1). The choice ρ₁ is the best one (found
  numerically). This remark is not used.
- Habicht and van der Waerden (1951) constructed N points on the unit sphere with least distance (8π/√3)^½ N^(−½) − O(N^(−2/3)). The theorem says that the least distance is at most
  (8π/√3)^½ N^(−½) − c/N + O(N^(−3/2)). The true second term is somewhere between.
- The term −cR is about −0.16 √N. It says how much the bound falls at least. How much is really lost is not settled here.
