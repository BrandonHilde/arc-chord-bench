import CirclePacking.TurningCount
import CirclePacking.TurningWall
import CirclePacking.TurningConstant
import CirclePacking.TurningInterior

/-!
# Leaves lie at the wall

`Sat X b`: a finite set of points of the disk of radius `b`, at mutual distances at least 2, to which no point can be
added. Behind each leaf there is an empty disk of radius 2 centred outside the big disk (`witness`). It follows that
the middle is in front of the leaf, that no point of `X` is behind it, and that it is tilted by at most
60 degrees plus `O(1/b)`.
-/

namespace CirclePacking.Turning

open Real Finset

structure Sat (X : Finset ℂ) (b : ℝ) : Prop where
  gen : Generic X
  sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 ≤ nsq (x - y)
  disk : ∀ x ∈ X, nsq x ≤ b ^ 2
  sat : ∀ z, nsq z ≤ b ^ 2 → ∃ x ∈ X, nsq (x - z) < 4

/-- A leaf `p → q` with the centre `c = (p + q)/2 + s (rotated q - p)` of its empty disk. -/
structure Leaf (b : ℝ) (p q c : ℂ) (s : ℝ) : Prop where
  hp : nsq p ≤ b ^ 2
  hq : nsq q ≤ b ^ 2
  long : 4 ≤ nsq (q - p)
  short : nsq (q - p) < 16
  s0 : 0 < s
  cre : c.re = (p.re + q.re) / 2 + s * (q.im - p.im)
  cim : c.im = (p.im + q.im) / 2 - s * (q.re - p.re)
  rad : nsq (q - p) * (1 / 4 + s ^ 2) = 4
  out : b ^ 2 < nsq c

theorem witness {X : Finset ℂ} {b : ℝ} (S : Sat X b) {p q : ℂ} (h : (p, q) ∈ leaves X) :
    ∃ c s, Leaf b p q c s ∧ ∀ z ∈ X, 4 ≤ nsq (z - c) := by
  obtain ⟨⟨w, hw⟩, hn⟩ := mem_leaves.1 h
  obtain ⟨s₀, _, h2, h3⟩ := hw.param
  rcases roll hw.1 hw.2.1 hw.ne h2 h3 with h4 | ⟨c, c1, c2, c3, c4⟩
  · exact absurd h4 hn
  obtain ⟨s, rfl⟩ := exists_ctr hw.ne (c2.trans c1.symm)
  have l0 := nsq_pos (sub_ne_zero.2 hw.ne)
  refine ⟨_, s, ⟨S.disk p hw.1, S.disk q hw.2.1, S.sep q hw.2.1 p hw.1 hw.ne, ?_, ?_, rfl, rfl,
    by rw [← ctr_x]; exact c1, ?_⟩, c4⟩
  · nlinarith [sq_nonneg s₀]
  · rw [ctr_side] at c3; by_contra hh; push Not at hh; nlinarith
  · by_contra hh
    push Not at hh
    obtain ⟨x, hx, h5⟩ := S.sat _ hh
    linarith [c4 x hx]

/-- The arithmetic in `Leaf.front`: a point `α p + β q` with `α + β = 1 + g ≥ 1` cannot be behind the leaf. -/
lemma behind {b α β g l M P Q : ℝ} (hb : 100 ≤ b) (α0 : 0 < α) (β0 : 0 < β) (hg : g = α + β - 1)
    (g0 : 0 ≤ g) (l4 : 4 ≤ l) (l16 : l < 16) (hM : M = α * P + β * Q) (p1 : (b - 2) ^ 2 ≤ P)
    (q1 : (b - 2) ^ 2 ≤ Q) (k1 : α * β * l ≤ g * (4 - g * M + α * β * l))
    (i2 : (1 + g) * M - α * β * l ≤ b ^ 2) (hvp : 4 ≤ β * (β - g) * l + g * (M - P))
    (hvq : 4 ≤ α * (α - g) * l + g * (M - Q)) : False := by
  have hs : 1 + g = α + β := by rw [hg]; ring
  have B1 : 9604 ≤ (b - 2) ^ 2 := by nlinarith
  have M1 : (1 + g) * (b - 2) ^ 2 ≤ M := by
    rw [hM, hs]
    linarith [mul_le_mul_of_nonneg_left p1 α0.le, mul_le_mul_of_nonneg_left q1 β0.le]
  have M2 : 9604 ≤ M := by nlinarith
  have ab00 : 0 < α * β := mul_pos α0 β0
  obtain ⟨W, hW⟩ : ∃ W, W = α * β * l := ⟨_, rfl⟩
  have W4 : 4 * (α * β) ≤ W := by rw [hW]; nlinarith
  have W0 : 0 < W := by linarith
  have ab : W ≤ 4 * (1 + g) ^ 2 := by
    have h1 : 4 * (α * β) ≤ (1 + g) ^ 2 := by rw [hs]; linarith [sq_nonneg (α - β)]
    have h2 : W ≤ α * β * 16 := by rw [hW]; exact mul_le_mul_of_nonneg_left l16.le ab00.le
    linarith
  rw [← hW] at k1 i2
  have g1 : g ≤ 1 / 20 := by
    have h3 : (1 + g) * ((1 + g) * (b - 2) ^ 2) ≤ (1 + g) * M := mul_le_mul_of_nonneg_left M1 (by linarith)
    have h4 : (1 + g) ^ 2 * ((b - 2) ^ 2 - 4) ≤ b ^ 2 := by linarith
    by_contra hh; push Not at hh
    have h5 : 1.1025 ≤ (1 + g) ^ 2 := by nlinarith
    have h6 : 1.1025 * ((b - 2) ^ 2 - 4) ≤ (1 + g) ^ 2 * ((b - 2) ^ 2 - 4) :=
      mul_le_mul_of_nonneg_right h5 (by linarith)
    nlinarith
  have gM : 0 ≤ g * M := mul_nonneg g0 (by linarith)
  have h1 : g * W ≤ 1 / 20 * W := mul_le_mul_of_nonneg_right g1 W0.le
  have k2 : W * (19 / 20) ≤ g * (4 - g * M) := by linarith
  have gpos : 0 < g := by
    rcases g0.eq_or_lt with e | e
    · rw [← e] at k2; linarith
    · exact e
  have k3 : g * M ≤ 4 := by
    by_contra hh; push Not at hh
    have := mul_pos gpos (sub_pos.2 hh)
    linarith
  have k4 : W * (19 / 20) ≤ 4 * g := by linarith [mul_nonneg g0 gM]
  have g2 : g ≤ 1 / 2401 := by
    have := mul_le_mul_of_nonneg_left M2 g0
    linarith
  have hab : α * β * (19 / 20) ≤ g := by linarith
  -- `x` is the smaller of the two coefficients, and `y` the larger one
  have fin : ∀ x y R : ℝ, 0 < x → x ≤ y → 1 + g = x + y → x * y * (19 / 20) ≤ g → 9604 ≤ R →
      4 ≤ x * (x - g) * l + g * (M - R) → False := by
    intro x y R x0 hxy hs hh hR hv
    have a5 : 1 / 2 ≤ y := by linarith
    have b4 : x * (1 / 2) ≤ x * y := mul_le_mul_of_nonneg_left a5 x0.le
    have b5 : x ≤ 2.2 * g := by linarith
    have h5 : x * x * l ≤ x * x * 16 := mul_le_mul_of_nonneg_left l16.le (mul_pos x0 x0).le
    have h5' : 0 ≤ x * g * l := mul_nonneg (mul_nonneg x0.le g0) (by linarith)
    have h6 : x * x ≤ 2.2 * g * (2.2 * g) := mul_le_mul b5 b5 x0.le (by linarith)
    have h7 : g * g ≤ g * (1 / 2401) := mul_le_mul_of_nonneg_left g2 g0
    have h8 : g * 9604 ≤ g * R := mul_le_mul_of_nonneg_left hR g0
    linarith
  rcases le_total β α with h | h
  · exact fin β α P β0 h (by linarith) (by linarith) (B1.trans p1) hvp
  · exact fin α β Q α0 h hs hab (B1.trans q1) hvq

namespace Leaf

variable {b s : ℝ} {p q c : ℂ}

/-- `s ℓ² ≤ 8`. -/
lemma sl (L : Leaf b p q c s) : s * nsq (q - p) ≤ 8 := by
  have := L.rad; have := L.short; have := L.long
  nlinarith [sq_nonneg (s - 1 / 2), L.s0]

lemma pc (L : Leaf b p q c s) : nsq (p - c) = 4 := by
  rw [← L.rad]; simp only [nsq, Complex.sub_re, Complex.sub_im, L.cre, L.cim]; ring

lemma qc (L : Leaf b p q c s) : nsq (q - c) = 4 := by
  rw [← L.rad]; simp only [nsq, Complex.sub_re, Complex.sub_im, L.cre, L.cim]; ring

/-- The leaf is tilted by at most 60 degrees, measured from the centre of the empty disk. -/
lemma tilt_c (L : Leaf b p q c s) : 0 < crs c (q - p) ∧ dt c (q - p) ^ 2 ≤ 3 * crs c (q - p) ^ 2 := by
  have h1 := L.pc
  have h2 := L.qc
  have s0 := L.s0
  have hl := L.long
  have hr := L.rad
  have ho := L.out
  have hC : 0 < nsq c := lt_of_le_of_lt (sq_nonneg b) ho
  -- components of `c - p` and `c - q` along `c`
  have a1 : 0 < dt (c - p) c := by
    have : nsq p = nsq c - 2 * dt (c - p) c + nsq (p - c) := by
      simp only [nsq, dt, Complex.sub_re, Complex.sub_im]; ring
    linarith [L.hp]
  have b1 : 0 < dt (c - q) c := by
    have : nsq q = nsq c - 2 * dt (c - q) c + nsq (q - c) := by
      simp only [nsq, dt, Complex.sub_re, Complex.sub_im]; ring
    linarith [L.hq]
  obtain ⟨P, hP⟩ : ∃ P, P = dt (c - p) c + dt (c - q) c := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = dt (c - p) c - dt (c - q) c := ⟨_, rfl⟩
  have e1 : P = 2 * s * crs c (q - p) := by
    rw [hP]; simp only [dt, crs, Complex.sub_re, Complex.sub_im, L.cre, L.cim]; ring
  have e2 : D = dt c (q - p) := by
    rw [hD]; simp only [dt, Complex.sub_re, Complex.sub_im]; ring
  have e3 : dt c (q - p) ^ 2 + crs c (q - p) ^ 2 = nsq c * nsq (q - p) := by
    simp only [dt, crs, nsq, Complex.sub_re, Complex.sub_im]; ring
  have N0 : 0 < crs c (q - p) := by
    have : 0 < P := by rw [hP]; linarith
    rw [e1] at this
    by_contra hh; push Not at hh; nlinarith
  have hDP : D ^ 2 ≤ P ^ 2 := by rw [hD, hP]; nlinarith
  rw [e2, e1] at hDP
  refine ⟨N0, ?_⟩
  -- `4 s² ≤ 3`
  have h4 : 4 * s ^ 2 ≤ 3 := by nlinarith [sq_nonneg s]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (crs c (q - p)))]

lemma crs_pq (L : Leaf b p q c s) : crs p q = crs c (q - p) - s * nsq (q - p) := by
  simp only [crs, nsq, Complex.sub_re, Complex.sub_im, L.cre, L.cim]; ring

/-- The middle is far in front of the leaf. -/
lemma left (L : Leaf b p q c s) (hb : 100 ≤ b) : b - 8 < crs p q := by
  obtain ⟨h1, h2⟩ := L.tilt_c
  have e3 : dt c (q - p) ^ 2 + crs c (q - p) ^ 2 = nsq c * nsq (q - p) := by
    simp only [dt, crs, nsq, Complex.sub_re, Complex.sub_im]; ring
  have h3 : b ^ 2 < crs c (q - p) ^ 2 := by nlinarith [L.out, L.long, sq_nonneg b]
  have h4 : b < crs c (q - p) := by nlinarith
  rw [L.crs_pq]; linarith [L.sl]

/-- All points of the leaf are close to the wall. -/
lemma near (L : Leaf b p q c s) (hb : 100 ≤ b) {z : ℂ} (hz : nsq (z - c) ≤ 4) : (b - 2) ^ 2 ≤ nsq z := by
  have h1 : ‖z - c‖ ≤ 2 := by
    rw [nsq_eq] at hz; nlinarith [norm_nonneg (z - c)]
  have h2 : b ≤ ‖c‖ := by
    have := L.out; rw [nsq_eq] at this; nlinarith [norm_nonneg c]
  have h3 : ‖c‖ ≤ ‖z‖ + ‖z - c‖ := by
    have := norm_sub_le z (z - c); simpa using this
  rw [nsq_eq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The points of the segment are in the empty disk. -/
lemma seg (L : Leaf b p q c s) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) {z : ℂ}
    (h1 : z.re = p.re + r * (q.re - p.re)) (h2 : z.im = p.im + r * (q.im - p.im)) : nsq (z - c) ≤ 4 := by
  have : nsq (z - c) = nsq (p - c) * (1 - r) + nsq (q - c) * r - r * (1 - r) * nsq (q - p) := by
    simp only [nsq, Complex.sub_re, Complex.sub_im, h1, h2]; ring
  rw [this, L.pc, L.qc]
  nlinarith [mul_nonneg r0 (sub_nonneg.2 r1), nsq_nonneg (q - p),
    mul_nonneg (mul_nonneg r0 (sub_nonneg.2 r1)) (nsq_nonneg (q - p))]

/-- No point of `X` is behind the leaf. -/
theorem front (L : Leaf b p q c s) (hb : 100 ≤ b) {v : ℂ} (hv : nsq v ≤ b ^ 2) (hc : 4 ≤ nsq (v - c))
    (hvp : v ≠ p → 4 ≤ nsq (v - p)) (hvq : v ≠ q → 4 ≤ nsq (v - q)) (h1 : 0 < crs p v) (h2 : 0 < crs v q) :
    0 < crs (q - p) (v - p) := by
  have hN := L.left hb
  have N0 : 0 < crs p q := by linarith
  have np : v ≠ p := by rintro rfl; simp only [crs] at h1; linarith
  have nq : v ≠ q := by rintro rfl; simp only [crs] at h2; linarith
  replace hvp := hvp np
  replace hvq := hvq nq
  by_contra hn
  push Not at hn
  obtain ⟨α, hα⟩ : ∃ α, α = crs v q / crs p q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = crs p v / crs p q := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  have β0 : 0 < β := by rw [hβ]; positivity
  have vre : v.re = α * p.re + β * q.re := by
    rw [hα, hβ]; field_simp; simp only [crs]; ring
  have vim : v.im = α * p.im + β * q.im := by
    rw [hα, hβ]; field_simp; simp only [crs]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = α + β - 1 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by
    have : crs (q - p) (v - p) = crs p q * (1 - α - β) := by
      simp only [crs, Complex.sub_re, Complex.sub_im, vre, vim]; ring
    rw [this] at hn
    by_contra hh; push Not at hh; nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l = nsq (q - p) := ⟨_, rfl⟩
  have l4 : 4 ≤ l := hl ▸ L.long
  have l16 : l < 16 := hl ▸ L.short
  obtain ⟨M, hM⟩ : ∃ M, M = α * nsq p + β * nsq q := ⟨_, rfl⟩
  have i1 : nsq (v - c) = 4 - α * β * l + g * (M - nsq c + 4) +
      (α * (nsq (p - c) - 4) + β * (nsq (q - c) - 4)) := by
    rw [hg, hl, hM]; simp only [nsq, Complex.sub_re, Complex.sub_im, vre, vim]; ring
  have i2 : nsq v = (1 + g) * M - α * β * l := by
    rw [hg, hl, hM]; simp only [nsq, Complex.sub_re, Complex.sub_im, vre, vim]; ring
  have i3 : nsq (v - p) = β * (β - g) * l + g * (M - nsq p) := by
    rw [hg, hl, hM]; simp only [nsq, Complex.sub_re, Complex.sub_im, vre, vim]; ring
  have i4 : nsq (v - q) = α * (α - g) * l + g * (M - nsq q) := by
    rw [hg, hl, hM]; simp only [nsq, Complex.sub_re, Complex.sub_im, vre, vim]; ring
  rw [L.pc, L.qc] at i1
  have p1 : (b - 2) ^ 2 ≤ nsq p := L.near hb L.pc.le
  have q1 : (b - 2) ^ 2 ≤ nsq q := L.near hb L.qc.le
  rw [i3] at hvp
  rw [i4] at hvq
  refine behind hb α0 β0 hg g0 l4 l16 hM p1 q1 ?_ (by rw [← i2]; exact hv) hvp hvq
  have : g * (M - nsq c + 4) ≤ g * (4 - g * M + α * β * l) :=
    mul_le_mul_of_nonneg_left (by nlinarith [L.out]) g0
  linarith

end Leaf

/-- The set of leaves of a saturated set is a closed curve round the middle. -/
theorem Sat.star {X : Finset ℂ} {b : ℝ} (S : Sat X b) (hb : 100 ≤ b) (ne : (flags X).Nonempty) : Star X where
  gen := S.gen
  ne := ne
  left p q h := by
    obtain ⟨c, s, L, _⟩ := witness S h
    linarith [L.left hb]
  front p q h v hv h1 h2 := by
    obtain ⟨c, s, L, h4⟩ := witness S h
    obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 h
    exact L.front hb (S.disk v hv) (h4 v hv) (fun e => S.sep v hv p hw.1 e) (fun e => S.sep v hv q hw.2.1 e) h1 h2

end CirclePacking.Turning
