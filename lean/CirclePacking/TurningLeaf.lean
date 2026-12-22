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

/-- The arithmetic in `Leaf.front`. A point `v = α p + β q` with `α + β = 1 + g ≥ 1` is `4/b`-close to the point `w` of
the leaf in front of it, and `w` is `2/b`-close to one end of the leaf. Here `x` and `y` are the distances from `w` to
the ends and `k = ‖v - w‖`. -/
lemma behind {b x y k : ℝ} (hb : 10 ≤ b) (hx : 0 ≤ x) (hk : k * b ≤ 4) (h1 : x * y * b ^ 2 ≤ 4)
    (h2 : 2 ≤ k + x) (h3 : 2 ≤ k + y) : False := by
  have k1 : k ≤ 0.4 := by nlinarith
  have h4 : 1.6 * 1.6 ≤ x * y := mul_le_mul (by linarith) (by linarith) (by norm_num) hx
  nlinarith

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
lemma left (L : Leaf b p q c s) (hb : 10 ≤ b) : b - 8 < crs p q := by
  obtain ⟨h1, h2⟩ := L.tilt_c
  have e3 : dt c (q - p) ^ 2 + crs c (q - p) ^ 2 = nsq c * nsq (q - p) := by
    simp only [dt, crs, nsq, Complex.sub_re, Complex.sub_im]; ring
  have h3 : b ^ 2 < crs c (q - p) ^ 2 := by nlinarith [L.out, L.long, sq_nonneg b]
  have h4 : b < crs c (q - p) := by nlinarith
  rw [L.crs_pq]; linarith [L.sl]

/-- All points of the leaf are close to the wall. -/
lemma near (L : Leaf b p q c s) (hb : 10 ≤ b) {z : ℂ} (hz : nsq (z - c) ≤ 4) : (b - 2) ^ 2 ≤ nsq z := by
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
theorem front (L : Leaf b p q c s) (hb : 10 ≤ b) {v : ℂ} (hv : nsq v ≤ b ^ 2) (hc : 4 ≤ nsq (v - c))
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
  -- the point `w` of the leaf in front of `v`: `v = (1 + g) w`
  obtain ⟨S, hS⟩ : ∃ S, S = crs v q + crs p v := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have hSN : crs p q ≤ S := by
    have : crs (q - p) (v - p) = crs p q - S := by
      rw [hS]; simp only [crs, Complex.sub_re, Complex.sub_im]; ring
    rw [this] at hn; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = crs v q / S := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = crs p v / S := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = crs p q / S := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  have β0 : 0 < β := by rw [hβ]; positivity
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm, div_le_one S0]; exact hSN
  have hab : α + β = 1 := by rw [hα, hβ, ← add_div, ← hS, div_self S0.ne']
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨α * p.re + β * q.re, α * p.im + β * q.im⟩ := ⟨_, rfl⟩
  have wre : w.re = m * v.re := by
    rw [hw, hα, hβ, hm]; field_simp; simp only [crs]; ring
  have wim : w.im = m * v.im := by
    rw [hw, hα, hβ, hm]; field_simp; simp only [crs]; ring
  have b0 : 0 < b := by linarith
  -- the power of `w` and of `v` with respect to the empty disk
  have e1 : nsq (w - c) = 4 - α * β * nsq (q - p) := by
    have hα' : α = 1 - β := by linarith
    have : nsq (w - c) = α * nsq (p - c) + β * nsq (q - c) - α * β * nsq (q - p) := by
      rw [hw, hα']; simp only [nsq, Complex.sub_re, Complex.sub_im]; ring
    rw [this, L.pc, L.qc]; linear_combination 4 * hab
  have e2 : nsq (w - c) = m * nsq (v - c) - m * (1 - m) * nsq v + (1 - m) * nsq c := by
    simp only [nsq, Complex.sub_re, Complex.sub_im, wre, wim]; ring
  have h3 : α * β * nsq (q - p) ≤ (1 - m) * (4 - b ^ 2 * (1 - m)) := by
    have a1 : m * 4 ≤ m * nsq (v - c) := mul_le_mul_of_nonneg_left hc m0.le
    have a2 : m * (1 - m) * nsq v ≤ m * (1 - m) * b ^ 2 :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg m0.le (by linarith))
    have a3 : (1 - m) * b ^ 2 ≤ (1 - m) * nsq c := mul_le_mul_of_nonneg_left L.out.le (by linarith)
    linarith
  have h4 : 0 < α * β * nsq (q - p) := mul_pos (mul_pos α0 β0) (by linarith [L.long])
  have h5 : (1 - m) * b ^ 2 ≤ 4 := by
    by_contra hh; push Not at hh
    have : (1 - m) * (4 - b ^ 2 * (1 - m)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have vb : ‖v‖ ≤ b := by rw [nsq_eq] at hv; exact le_of_sq_le_sq hv b0.le
  have e3 : ‖v - w‖ = (1 - m) * ‖v‖ := by
    have : v - w = ((1 - m : ℝ) : ℂ) * v := by
      apply Complex.ext
      · simp [wre]; ring
      · simp [wim]; ring
    rw [this, norm_mul, Complex.norm_real, norm_of_nonneg (by linarith)]
  have e4 : ‖w - p‖ = β * ‖q - p‖ := by
    have hα' : α = 1 - β := by linarith
    have : w - p = ((β : ℝ) : ℂ) * (q - p) := by
      rw [hw, hα']; apply Complex.ext <;> simp <;> ring
    rw [this, norm_mul, Complex.norm_real, norm_of_nonneg β0.le]
  have e5 : ‖w - q‖ = α * ‖q - p‖ := by
    have hβ' : β = 1 - α := by linarith
    have : w - q = ((-α : ℝ) : ℂ) * (q - p) := by
      rw [hw, hβ']; apply Complex.ext <;> simp <;> ring
    rw [this, norm_mul, Complex.norm_real, norm_neg, norm_of_nonneg α0.le]
  have t1 := norm_add_le (v - w) (w - p)
  have t2 := norm_add_le (v - w) (w - q)
  rw [sub_add_sub_cancel, e3, e4] at t1
  rw [sub_add_sub_cancel, e3, e5] at t2
  have two : ∀ z : ℂ, 4 ≤ nsq z → 2 ≤ ‖z‖ := by
    intro z hz; rw [nsq_eq] at hz; nlinarith [norm_nonneg z]
  have k1 : (1 - m) * ‖v‖ * b ≤ 4 := by
    have : (1 - m) * ‖v‖ * b ≤ (1 - m) * b * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vb (by linarith)) b0.le
    linarith
  refine behind hb (x := β * ‖q - p‖) (y := α * ‖q - p‖) (by positivity) k1 ?_ ((two _ hvp).trans t1)
    ((two _ hvq).trans t2)
  have e6 : β * ‖q - p‖ * (α * ‖q - p‖) = α * β * nsq (q - p) := by rw [nsq_eq]; ring
  rw [e6]
  have : α * β * nsq (q - p) * b ^ 2 ≤ (1 - m) * (4 - b ^ 2 * (1 - m)) * b ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith [sq_nonneg (b ^ 2 * (1 - m) - 2)]

end Leaf

/-- The set of leaves of a saturated set is a closed curve round the middle. -/
theorem Sat.star {X : Finset ℂ} {b : ℝ} (S : Sat X b) (hb : 10 ≤ b) (ne : (flags X).Nonempty) : Star X where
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
