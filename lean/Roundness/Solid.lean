import Roundness.Paths

/-!
# The solid `|x₊|² + e |x₋|² ≤ 1` and its basic facts
-/

set_option linter.unusedSectionVars false

open Set

namespace Roundness

/-- Euclidean space of dimension `N`. -/
abbrev V (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `s²` for `s ≥ 0` and `e s²` for `s ≤ 0`. -/
noncomputable def gam (e s : ℝ) : ℝ := (max s 0) ^ 2 + e * (max (-s) 0) ^ 2

/-- Half the derivative of `gam`. -/
noncomputable def dgam (e s : ℝ) : ℝ := max s 0 - e * max (-s) 0

theorem gam_pos {e s : ℝ} (h : 0 ≤ s) : gam e s = s ^ 2 := by
  simp [gam, max_eq_left h, max_eq_right (neg_nonpos.2 h)]

theorem gam_neg {e s : ℝ} (h : s ≤ 0) : gam e s = e * s ^ 2 := by
  simp [gam, max_eq_right h, max_eq_left (neg_nonneg.2 h)]

theorem dgam_pos {e s : ℝ} (h : 0 ≤ s) : dgam e s = s := by
  simp [dgam, max_eq_left h, max_eq_right (neg_nonpos.2 h)]

theorem dgam_neg {e s : ℝ} (h : s ≤ 0) : dgam e s = e * s := by
  simp [dgam, max_eq_right h, max_eq_left (neg_nonneg.2 h)]

theorem gam_smul {e c s : ℝ} (hc : 0 ≤ c) : gam e (c * s) = c ^ 2 * gam e s := by
  rcases le_total 0 s with h | h
  · rw [gam_pos h, gam_pos (mul_nonneg hc h)]; ring
  · rw [gam_neg h, gam_neg (mul_nonpos_of_nonneg_of_nonpos hc h)]; ring

section
variable {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1)
include e0 e1

theorem gam_ge (s : ℝ) : e * s ^ 2 ≤ gam e s := by
  rcases le_total 0 s with h | h
  · rw [gam_pos h]; nlinarith [sq_nonneg s]
  · rw [gam_neg h]

theorem gam_le (s : ℝ) : gam e s ≤ s ^ 2 := by
  rcases le_total 0 s with h | h
  · rw [gam_pos h]
  · rw [gam_neg h]; nlinarith [sq_nonneg s]

theorem gam_nonneg (s : ℝ) : 0 ≤ gam e s := (by positivity : 0 ≤ e * s ^ 2).trans (gam_ge e0 e1 s)

theorem dgam_sq (s : ℝ) : e * gam e s ≤ dgam e s ^ 2 := by
  rcases le_total 0 s with h | h
  · rw [gam_pos h, dgam_pos h]; nlinarith [sq_nonneg s]
  · rw [gam_neg h, dgam_neg h]; nlinarith [sq_nonneg s]

theorem dgam_lip (s t : ℝ) : (dgam e s - dgam e t) ^ 2 ≤ (s - t) ^ 2 := by
  have aux : ∀ s t : ℝ, 0 ≤ s → t ≤ 0 → (s - e * t) ^ 2 ≤ (s - t) ^ 2 := by
    intro s t hs ht
    apply pow_le_pow_left₀ <;> nlinarith
  rcases le_total 0 s with h | h <;> rcases le_total 0 t with h' | h'
  · rw [dgam_pos h, dgam_pos h']
  · rw [dgam_pos h, dgam_neg h']; exact aux s t h h'
  · rw [dgam_neg h, dgam_pos h', ← neg_sub, neg_sq, ← neg_sub t s, neg_sq]; exact aux t s h' h
  · rw [dgam_neg h, dgam_neg h', ← mul_sub, mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.2 (show e ^ 2 ≤ 1 by nlinarith)) (sq_nonneg (s - t))]

theorem gam_upper (s t : ℝ) : gam e t ≤ gam e s + 2 * dgam e s * (t - s) + (t - s) ^ 2 := by
  rcases le_total 0 s with h | h <;> rcases le_total 0 t with h' | h'
  · rw [gam_pos h, gam_pos h', dgam_pos h]; nlinarith
  · rw [gam_pos h, gam_neg h', dgam_pos h]; nlinarith [sq_nonneg t]
  · rw [gam_neg h, gam_pos h', dgam_neg h]
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (sq_nonneg s),
      mul_nonneg (sub_nonneg.2 e1) (mul_nonneg h' (neg_nonneg.2 h))]
  · rw [gam_neg h, gam_neg h', dgam_neg h]
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (sq_nonneg (t - s))]

theorem gam_lower (s t : ℝ) : gam e s + 2 * dgam e s * (t - s) ≤ gam e t := by
  rcases le_total 0 s with h | h <;> rcases le_total 0 t with h' | h'
  · rw [gam_pos h, gam_pos h', dgam_pos h]; nlinarith [sq_nonneg (t - s)]
  · rw [gam_pos h, gam_neg h', dgam_pos h]
    nlinarith [mul_nonneg h (neg_nonneg.2 h'), mul_nonneg e0.le (sq_nonneg t), sq_nonneg s]
  · rw [gam_neg h, gam_pos h', dgam_neg h]
    nlinarith [mul_nonneg e0.le (mul_nonneg h' (neg_nonneg.2 h)), mul_nonneg e0.le (sq_nonneg s),
      sq_nonneg t]
  · rw [gam_neg h, gam_neg h', dgam_neg h]; nlinarith [mul_nonneg e0.le (sq_nonneg (t - s))]

/-- **Fact 3.** -/
theorem gam_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + e * b ^ 2 - 2 * (a * b) ≤ gam e (a - b) := by
  rcases le_total b a with h | h
  · rw [gam_pos (sub_nonneg.2 h)]; nlinarith [mul_nonneg (sub_nonneg.2 e1) (sq_nonneg b)]
  · rw [gam_neg (sub_nonpos.2 h)]
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (mul_nonneg ha (sub_nonneg.2 h)),
      mul_nonneg (sub_nonneg.2 e1) (mul_nonneg ha hb)]

end

variable {N : ℕ}

/-- The function whose level set is the surface. -/
noncomputable def G (e : ℝ) (x : V N) : ℝ := ∑ i, gam e (x i)

/-- The convex solid. -/
def solid (N : ℕ) (e : ℝ) : Set (V N) := {x | G e x ≤ 1}

theorem G_smul {e c : ℝ} (hc : 0 ≤ c) (x : V N) : G e (c • x) = c ^ 2 * G e x := by
  simp only [G, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, gam_smul hc]

theorem continuous_G (e : ℝ) : Continuous (G e : V N → ℝ) := by
  unfold G gam
  fun_prop

theorem isClosed_solid (e : ℝ) : IsClosed (solid N e) := isClosed_le (continuous_G e) continuous_const

/-- Half the gradient of `G`. -/
noncomputable def grad (e : ℝ) (x : V N) : V N := WithLp.toLp 2 fun i => dgam e (x i)

section
variable {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1)
include e0 e1

theorem G_ge (x : V N) : e * ‖x‖ ^ 2 ≤ G e x := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => gam_ge e0 e1 _

theorem G_nonneg (x : V N) : 0 ≤ G e x := Finset.sum_nonneg fun _ _ => gam_nonneg e0 e1 _

theorem G_lower (x y : V N) : G e x + 2 * inner ℝ (grad e x) (y - x) ≤ G e y := by
  simp only [G, grad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
    ← Finset.sum_add_distrib, PiLp.sub_apply]
  exact Finset.sum_le_sum fun i _ => by linarith [gam_lower e0 e1 (x i) (y i)]

theorem G_upper (x y : V N) : G e y ≤ G e x + 2 * inner ℝ (grad e x) (y - x) + ‖y - x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [G, grad, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
    ← Finset.sum_add_distrib, PiLp.sub_apply]
  exact Finset.sum_le_sum fun i _ => by linarith [gam_upper e0 e1 (x i) (y i)]

theorem grad_sq (x : V N) : e * G e x ≤ ‖grad e x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, G, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => dgam_sq e0 e1 _

theorem grad_lip (x y : V N) : ‖grad e x - grad e y‖ ≤ ‖x - y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => dgam_lip e0 e1 _ _

theorem convex_solid : Convex ℝ (solid N e) := by
  intro x hx y hy a b ha hb hab
  have h1 := G_lower e0 e1 (a • x + b • y) x
  have h2 := G_lower e0 e1 (a • x + b • y) y
  have hx' : G e x ≤ 1 := hx
  have hy' : G e y ≤ 1 := hy
  change G e (a • x + b • y) ≤ 1
  have key : a * inner ℝ (grad e (a • x + b • y)) (x - (a • x + b • y))
      + b * inner ℝ (grad e (a • x + b • y)) (y - (a • x + b • y)) = 0 := by
    simp only [inner_sub_right, inner_add_right, inner_smul_right]
    linear_combination (-(a * inner ℝ (grad e (a • x + b • y)) x
      + b * inner ℝ (grad e (a • x + b • y)) y)) * hab
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have h5 := mul_le_mul_of_nonneg_left hx' ha
  have h6 := mul_le_mul_of_nonneg_left hy' hb
  have h7 : a * G e (a • x + b • y) + b * G e (a • x + b • y) = G e (a • x + b • y) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

theorem not_interior {x : V N} (h : 1 ≤ G e x) : x ∉ interior (solid N e) := by
  intro hin
  have cont : Filter.Tendsto (fun s : ℝ => (1 + s) • x) (nhds 0) (nhds x) := by
    have : Continuous fun s : ℝ => (1 + s) • x := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1
    (cont.eventually (isOpen_interior.mem_nhds hin))
  have m' : (1 + δ / 2) • x ∈ interior (solid N e) := hδ (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  have m : (1 + δ / 2) • x ∈ solid N e := interior_subset m'
  change G e _ ≤ 1 at m
  rw [G_smul (by linarith)] at m
  nlinarith [mul_pos δ0 δ0]

theorem frontier_solid : frontier (solid N e) = {x | G e x = 1} := by
  ext x
  rw [frontier, (isClosed_solid e).closure_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 (not_lt.1 fun h => h2 ?_)
    exact interior_maximal (fun y (hy : G e y < 1) => hy.le)
      (isOpen_lt (continuous_G e) continuous_const) h
  · intro h
    exact ⟨le_of_eq h, not_interior e0 e1 (ge_of_eq h)⟩

/-- A curve where `G ≥ 1` gives a curve on the surface that is no longer. -/
theorem push {p q : V N} {L : ℝ} (h : Within {x | 1 ≤ G e x} p q L) (hp : G e p = 1)
    (hq : G e q = 1) : Within {x | G e x = 1} p q L := by
  rw [← frontier_solid e0 e1]
  refine Within.push (convex_solid e0 e1) (isClosed_solid e) ?_ (le_of_eq hp) (le_of_eq hq)
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, h1, h2, h3, fun t ht => not_interior e0 e1 (h4 t ht), h5⟩

/-- **Fact 2.** Near points of the surface are joined by a short curve on it. -/
theorem near {p q : V N} (hp : G e p = 1) (hq : G e q = 1) (hpq : ‖q - p‖ < √e) :
    Within {x | G e x = 1} p q (‖q - p‖ + ‖q - p‖ ^ 2 / (2 * √e)) := by
  set v := grad e p with hv
  set l := ‖q - p‖ with hl
  have s0 : 0 < √e := Real.sqrt_pos.2 e0
  have l0 : 0 ≤ l := norm_nonneg _
  have v1 : √e ≤ ‖v‖ := by
    apply Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    simpa [hp] using grad_sq e0 e1 p
  have v0 : 0 < ‖v‖ := s0.trans_le v1
  set k := -inner ℝ v (q - p) / ‖v‖ ^ 2 with hk
  have kv : k * ‖v‖ ^ 2 = -inner ℝ v (q - p) := by
    rw [hk]; field_simp
  have low := G_lower e0 e1 p q
  have upp := G_upper e0 e1 p q
  rw [← hv, hp, hq] at low upp
  rw [← hl] at upp
  have k0 : 0 ≤ k := div_nonneg (by linarith) (sq_nonneg _)
  have kl : k * ‖v‖ ≤ l ^ 2 / (2 * √e) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg k0 v0.le]
  have a1 : Within {x | 1 ≤ G e x} p (q + k • v) ‖q + k • v - p‖ := by
    apply within_segment
    intro t _
    have := G_lower e0 e1 p (p + t • (q + k • v - p))
    rw [add_sub_cancel_left, inner_smul_right, ← hv, hp] at this
    have z : inner ℝ v (q + k • v - p) = 0 := by
      rw [show q + k • v - p = (q - p) + k • v by abel, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, kv]
      ring
    rw [z] at this
    simpa using this
  have a2 : Within {x | 1 ≤ G e x} (q + k • v) q ‖q - (q + k • v)‖ := by
    apply within_segment
    intro t ht
    have hx : q + k • v + t • (q - (q + k • v)) = q + ((1 - t) * k) • v := by
      rw [sub_add_cancel_left, smul_neg, smul_smul, sub_mul, sub_smul, one_mul]
      abel
    rw [hx]
    have := G_lower e0 e1 q (q + ((1 - t) * k) • v)
    rw [add_sub_cancel_left, inner_smul_right, hq] at this
    have pos : 0 ≤ inner ℝ (grad e q) v := by
      have e3 : inner ℝ (grad e q) v = ‖v‖ ^ 2 - inner ℝ (v - grad e q) v := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have e4 := real_inner_le_norm (v - grad e q) v
      have e5 := grad_lip e0 e1 p q
      rw [← hv, norm_sub_rev p q, ← hl] at e5
      have e6 : ‖v - grad e q‖ * ‖v‖ ≤ ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) v0.le
      rw [e3]
      nlinarith
    have : 0 ≤ (1 - t) * k * inner ℝ (grad e q) v :=
      mul_nonneg (mul_nonneg (by linarith [ht.2]) k0) pos
    change 1 ≤ G e _
    linarith
  refine push e0 e1 ((a1.trans a2 (norm_nonneg _) (norm_nonneg _)).mono ?_) hp hq
  have n1 : ‖q + k • v - p‖ ≤ l := by
    refine abs_le_of_sq_le_sq' ?_ l0 |>.2
    rw [show q + k • v - p = (q - p) + k • v by abel, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg k0, real_inner_comm, ← hl]
    nlinarith [mul_nonneg k0 (mul_nonneg k0 (sq_nonneg ‖v‖))]
  have n2 : ‖q - (q + k • v)‖ = k * ‖v‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg k0]
  rw [n2]
  linarith

end

end Roundness
