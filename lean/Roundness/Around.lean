import Roundness.Paths

/-!
# A path that has to go around a ball

If a path from `p` to `-p` stays outside the open ball of radius `R` about `0`, its length is at
least `2 (√(ρ² - R²) + R arcsin (R / ρ))` with `ρ = ‖p‖`: straight to the ball, around, straight off.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Set
open scoped ENNReal

namespace Roundness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two points of a path give a lower limit for its length. -/
theorem dist_le_variation {c : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (h : L ≤ ‖c b - c a‖) :
    ENNReal.ofReal L ≤ eVariationOn c (Icc a b) := by
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [← dist_eq_norm, ← edist_dist]
  exact eVariationOn.edist_le c (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)

/-- Coordinate along `e`. -/
noncomputable def cx (e y : E) : ℝ := inner ℝ e y
/-- Distance from the line through `e`. -/
noncomputable def cy (e y : E) : ℝ := ‖y - cx e y • e‖

theorem cy_nonneg (e y : E) : 0 ≤ cy e y := norm_nonneg _

theorem continuous_cx (e : E) : Continuous (cx e) := by unfold cx; fun_prop
theorem continuous_cy (e : E) : Continuous (cy e) := by unfold cy cx; fun_prop

section
variable {e : E} (he : ‖e‖ = 1)
include he

theorem cx_cy (y : E) : cx e y ^ 2 + cy e y ^ 2 = ‖y‖ ^ 2 := by
  rw [cy, norm_sub_sq_real, inner_smul_right, norm_smul, he, mul_one, real_inner_comm,
    Real.norm_eq_abs, sq_abs]
  change _ + (_ - 2 * (cx e y * cx e y) + _) = _
  ring

/-- Any direction of the half plane `(cx, cy)` measures at most the true distance. -/
theorem planar {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (y z : E) :
    a * (cx e y - cx e z) + b * (cy e y - cy e z) ≤ ‖y - z‖ := by
  have h1 : cx e y - cx e z = cx e (y - z) := by simp only [cx, inner_sub_right]
  have h2 : |cy e y - cy e z| ≤ cy e (y - z) := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [cy, ← h1, sub_smul]
    congr 1
    abel
  have h3 := cx_cy he (y - z)
  have h4 : (cy e y - cy e z) ^ 2 ≤ cy e (y - z) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [← h3, ← h1]
  nlinarith [sq_nonneg (a * (cy e y - cy e z) - b * (cx e y - cx e z))]

/-- `y` lies on the ray at angle `α`, at distance at least `R`. -/
def OnRay (e : E) (R α : ℝ) (y : E) : Prop :=
  ∃ r, R ≤ r ∧ cx e y = r * Real.cos α ∧ cy e y = r * Real.sin α

theorem onRay_of_zero {R α : ℝ} {y : E} (hα : 0 < Real.sin α) (hR : 0 < R) (hy : R ≤ ‖y‖)
    (h : -Real.sin α * cx e y + Real.cos α * cy e y = 0) : OnRay e R α y := by
  have sc := Real.sin_sq_add_cos_sq α
  set r := cx e y * Real.cos α + cy e y * Real.sin α with hr
  have h1 : cx e y = r * Real.cos α := by
    rw [hr]; linear_combination (-cx e y) * sc + (-Real.sin α) * h
  have h2 : cy e y = r * Real.sin α := by
    rw [hr]; linear_combination (-cy e y) * sc + Real.cos α * h
  have h3 : 0 ≤ r := by
    by_contra hn
    push Not at hn
    have := cy_nonneg e y
    nlinarith
  have h4 : r ^ 2 = ‖y‖ ^ 2 := by
    rw [← cx_cy he y, h1, h2]
    linear_combination (-r ^ 2) * sc
  refine ⟨r, ?_, h1, h2⟩
  have : r = ‖y‖ := by
    rwa [sq_eq_sq₀ h3 (norm_nonneg _)] at h4
  rwa [this]

/-- From one ray to the next the path is at least as long as the chord of the circle. -/
theorem ray_step {R α h : ℝ} (hR : 0 < R) (h0 : 0 ≤ h) (h1 : h ≤ Real.pi) {y z : E}
    (hy : OnRay e R α y) (hz : OnRay e R (α + h) z) : 2 * R * Real.sin (h / 2) ≤ ‖z - y‖ := by
  obtain ⟨r, r1, r2, r3⟩ := hy
  obtain ⟨s, s1, s2, s3⟩ := hz
  have p := planar he (a := -Real.sin (α + h / 2)) (b := Real.cos (α + h / 2))
    (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _) z y
  rw [r2, r3, s2, s3] at p
  have e1 : Real.sin (α + h - (α + h / 2)) = Real.sin (h / 2) := by congr 1; ring
  have e2 : Real.sin (α + h / 2 - α) = Real.sin (h / 2) := by congr 1; ring
  rw [Real.sin_sub] at e1 e2
  have s0 : 0 ≤ Real.sin (h / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e3 : -Real.sin (α + h / 2) * (s * Real.cos (α + h) - r * Real.cos α)
      + Real.cos (α + h / 2) * (s * Real.sin (α + h) - r * Real.sin α)
      = (s + r) * Real.sin (h / 2) := by
    linear_combination s * e1 + r * e2
  rw [e3] at p
  nlinarith

/-- Turning part: from a ray at angle `α` through `k` more rays to the plane at a right angle. -/
theorem turning {R h T : ℝ} (hR : 0 < R) (h0 : 0 < h) {γ : ℝ → E} (k : ℕ) :
    ∀ {s α : ℝ}, s ≤ T → ContinuousOn γ (Icc s T) → (∀ t ∈ Icc s T, R ≤ ‖γ t‖) → 0 ≤ α →
      α + k * h = Real.pi / 2 → OnRay e R α (γ s) → cx e (γ T) = 0 →
      ENNReal.ofReal (k * (2 * R * Real.sin (h / 2))) ≤ eVariationOn γ (Icc s T) := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro s α hsT hc hn hα hk hs hT
    push_cast at hk
    have pi0 := Real.pi_pos
    have kh : 0 ≤ (k : ℝ) * h := by positivity
    have a1 : 0 < α + h := by linarith
    have a2 : α + h ≤ Real.pi / 2 := by nlinarith
    have sp : 0 < Real.sin (α + h) := Real.sin_pos_of_pos_of_lt_pi a1 (by linarith)
    have cp : 0 ≤ Real.cos (α + h) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) a2
    let F : ℝ → ℝ := fun t => -Real.sin (α + h) * cx e (γ t) + Real.cos (α + h) * cy e (γ t)
    have cF : ContinuousOn F (Icc s T) :=
      (((continuous_cx e).comp_continuousOn hc).const_mul _).add
        (((continuous_cy e).comp_continuousOn hc).const_mul _)
    have F0 : F s ≤ 0 := by
      obtain ⟨r, r1, r2, r3⟩ := hs
      have e1 : Real.sin (α + h - α) = Real.sin h := by congr 1; ring
      rw [Real.sin_sub] at e1
      have sh : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
      have : F s = -(r * Real.sin h) := by
        simp only [F, r2, r3]
        linear_combination (-r) * e1
      rw [this]
      have : 0 ≤ r * Real.sin h := mul_nonneg (hR.le.trans r1) sh
      linarith
    have F1 : 0 ≤ F T := by
      simp only [F, hT, mul_zero, zero_add]
      exact mul_nonneg cp (cy_nonneg _ _)
    obtain ⟨m, hm, Fm⟩ := intermediate_value_Icc hsT cF ⟨F0, F1⟩
    have hm' : OnRay e R (α + h) (γ m) := onRay_of_zero he sp hR (hn m hm) Fm
    have step := ray_step he hR h0.le (by linarith) hs hm'
    have v1 := dist_le_variation (c := γ) hm.1 step
    have v2 := ih hm.2 (hc.mono (Icc_subset_Icc_left hm.1))
      (fun t ht => hn t (Icc_subset_Icc_left hm.1 ht)) a1.le (by linarith) hm' hT
    have hs' := eVariationOn.Icc_add_Icc γ (s := univ) hm.1 hm.2 (mem_univ _)
    simp only [univ_inter] at hs'
    have sn : 0 ≤ Real.sin (h / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← hs', show ((k + 1 : ℕ) : ℝ) * (2 * R * Real.sin (h / 2))
        = 2 * R * Real.sin (h / 2) + k * (2 * R * Real.sin (h / 2)) by push_cast; ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add v1 v2

/-- Half of the way: from `ρ e` to the plane at a right angle. -/
theorem half_way {R ρ s T : ℝ} (hR : 0 < R) (hρ : R ≤ ρ) {γ : ℝ → E} (hsT : s ≤ T)
    (hc : ContinuousOn γ (Icc s T)) (hn : ∀ t ∈ Icc s T, R ≤ ‖γ t‖) (hs : γ s = ρ • e)
    (hT : cx e (γ T) = 0) :
    ENNReal.ofReal (√(ρ ^ 2 - R ^ 2) + R * Real.arcsin (R / ρ)) ≤ eVariationOn γ (Icc s T) := by
  have ρ0 : 0 < ρ := hR.trans_le hρ
  have q1 : R / ρ ≤ 1 := (div_le_one ρ0).2 hρ
  have q0 : 0 < R / ρ := div_pos hR ρ0
  set A := Real.arcsin (R / ρ) with hA
  have A0 : 0 < A := Real.arcsin_pos.2 q0
  have A1 : A ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have sA : Real.sin A = R / ρ := Real.sin_arcsin (by linarith) q1
  set α := Real.pi / 2 - A with hα
  have α0 : 0 ≤ α := by linarith
  have cα : Real.cos α = R / ρ := by rw [hα, Real.cos_pi_div_two_sub, sA]
  have sα0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi α0 (by linarith [Real.pi_pos])
  have sα : ρ * Real.sin α = √(ρ ^ 2 - R ^ 2) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    have h1 := Real.sin_sq_add_cos_sq α
    rw [cα] at h1
    have h2 : (R / ρ) * ρ = R := div_mul_cancel₀ _ ρ0.ne'
    linear_combination (-ρ ^ 2) * h1 + (R / ρ * ρ + R) * h2
  have xs : cx e (γ s) = ρ := by
    rw [hs, cx, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have ys : cy e (γ s) = 0 := by
    rw [cy, xs, hs, sub_self, norm_zero]
  -- reach the first ray
  obtain ⟨m, hm, ray, first⟩ : ∃ m ∈ Icc s T, OnRay e R α (γ m) ∧
      √(ρ ^ 2 - R ^ 2) ≤ ‖γ m - γ s‖ := by
    rcases eq_or_lt_of_le sα0 with h | h
    · refine ⟨s, left_mem_Icc.2 hsT, ⟨ρ, hρ, ?_, ?_⟩, ?_⟩
      · have : √(ρ ^ 2 - R ^ 2) = 0 := by rw [← sα, ← h, mul_zero]
        have h3 : ρ ^ 2 - R ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 this
        have h4 : ρ = R := by nlinarith
        rw [xs, cα, h4, div_self hR.ne', mul_one]
      · rw [ys, ← h, mul_zero]
      · rw [← sα, ← h, mul_zero]; exact norm_nonneg _
    · let F : ℝ → ℝ := fun t => -Real.sin α * cx e (γ t) + Real.cos α * cy e (γ t)
      have cF : ContinuousOn F (Icc s T) :=
        (((continuous_cx e).comp_continuousOn hc).const_mul _).add
          (((continuous_cy e).comp_continuousOn hc).const_mul _)
      have F0 : F s ≤ 0 := by
        simp only [F, xs, ys]
        nlinarith
      have F1 : 0 ≤ F T := by
        simp only [F, hT, mul_zero, zero_add, cα]
        exact mul_nonneg q0.le (cy_nonneg _ _)
      obtain ⟨m, hm, Fm⟩ := intermediate_value_Icc hsT cF ⟨F0, F1⟩
      refine ⟨m, hm, onRay_of_zero he h hR (hn m hm) Fm, ?_⟩
      have p := planar he (a := -Real.sin α) (b := Real.cos α)
        (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _) (γ m) (γ s)
      rw [xs, ys] at p
      have Fm' : -Real.sin α * cx e (γ m) + Real.cos α * cy e (γ m) = 0 := Fm
      rw [← sα]
      linarith
  have v1 := dist_le_variation (c := γ) hm.1 first
  have hs' := eVariationOn.Icc_add_Icc γ (s := univ) hm.1 hm.2 (mem_univ _)
  simp only [univ_inter] at hs'
  rw [← hs', ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
  refine add_le_add v1 ?_
  -- finer and finer chords
  have fine : ∀ k : ℕ, ENNReal.ofReal (R * A - R * A ^ 3 / (24 * (k + 1)))
      ≤ eVariationOn γ (Icc m T) := by
    intro k
    have k0 : (0 : ℝ) < k + 1 := by positivity
    have v := turning he hR (h := A / (k + 1)) (by positivity) (k + 1) hm.2
      (hc.mono (Icc_subset_Icc_left hm.1)) (fun t ht => hn t (Icc_subset_Icc_left hm.1 ht)) α0
      (by push_cast; field_simp; rw [hα]; ring) ray hT
    refine (ENNReal.ofReal_le_ofReal ?_).trans v
    have x0 : 0 < A / (k + 1) / 2 := by positivity
    have sn := (Real.sin_gt_sub_cube x0).le
    push_cast
    have e1 : (k + 1 : ℝ) * (2 * R * (A / (k + 1) / 2 - (A / (k + 1) / 2) ^ 3 / 6))
        = R * A - R * A ^ 3 / (24 * (k + 1) ^ 2) := by
      field_simp
      ring
    have e2 : R * A ^ 3 / (24 * (k + 1) ^ 2) ≤ R * A ^ 3 / (24 * (k + 1)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have e3 := mul_le_mul_of_nonneg_left sn (by positivity : 0 ≤ (k + 1 : ℝ) * (2 * R))
    nlinarith
  rcases eq_or_ne (eVariationOn γ (Icc m T)) ∞ with hv | hv
  · rw [hv]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hv]
    by_contra hlt
    push Not at hlt
    set v := (eVariationOn γ (Icc m T)).toReal
    obtain ⟨k, hk⟩ := exists_nat_gt (R * A ^ 3 / (24 * (R * A - v)))
    have d0 : 0 < R * A - v := by linarith
    have f := fine k
    rw [ENNReal.ofReal_le_iff_le_toReal hv] at f
    have k0 : (0 : ℝ) < k + 1 := by positivity
    rw [div_lt_iff₀ (by positivity)] at hk
    have : R * A ^ 3 / (24 * (k + 1)) < R * A - v := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

end

/-- **A path around a ball.** -/
theorem around {R : ℝ} (hR : 0 < R) {p : E} (hp : R ≤ ‖p‖) {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = -p)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, R ≤ ‖γ t‖) :
    ENNReal.ofReal (2 * (√(‖p‖ ^ 2 - R ^ 2) + R * Real.arcsin (R / ‖p‖)))
      ≤ eVariationOn γ (Icc 0 1) := by
  have ρ0 : 0 < ‖p‖ := hR.trans_le hp
  set e := ‖p‖⁻¹ • p with he'
  have he : ‖e‖ = 1 := by rw [he', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ρ0.ne']
  have pe : p = ‖p‖ • e := by rw [he', smul_inv_smul₀ ρ0.ne']
  have x0 : cx e (γ 0) = ‖p‖ := by
    rw [h0, cx, he', inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  have x1 : cx e (γ 1) = -‖p‖ := by
    rw [h1, cx, inner_neg_right, ← x0, h0, cx]
  have cX : ContinuousOn (fun t => cx e (γ t)) (Icc 0 1) := (continuous_cx e).comp_continuousOn hc
  obtain ⟨T, hT, XT⟩ := intermediate_value_Icc' zero_le_one cX
    (show (0 : ℝ) ∈ Icc _ _ by simp only [x0, x1]; constructor <;> linarith)
  have XT' : cx e (γ T) = 0 := XT
  have v1 := half_way he hR hp hT.1 (hc.mono (Icc_subset_Icc_right hT.2))
    (fun t ht => hn t (Icc_subset_Icc_right hT.2 ht)) (h0.trans pe) XT'
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 (1 - T)) (Icc T 1) := by
    intro t ht
    simp only [mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have v2 := half_way (e := -e) (by rw [norm_neg, he]) hR hp (γ := γ ∘ fun t => 1 - t)
    (s := 0) (T := 1 - T) (by linarith [hT.2])
    ((hc.mono (Icc_subset_Icc_left hT.1)).comp (by fun_prop) hm)
    (fun t ht => hn _ (Icc_subset_Icc_left hT.1 (hm ht)))
    (by simp only [Function.comp, sub_zero, h1, smul_neg]; rw [← pe])
    (by
      simp only [Function.comp, sub_sub_cancel]
      rw [cx, inner_neg_left, neg_eq_zero]
      exact XT')
  have v3 := eVariationOn.comp_le_of_antitoneOn γ (s := Icc T 1) (t := Icc 0 (1 - T))
    (fun t : ℝ => 1 - t) (fun a _ b _ hab => sub_le_sub_left hab 1) hm
  have hs' := eVariationOn.Icc_add_Icc γ (s := univ) hT.1 hT.2 (mem_univ _)
  simp only [univ_inter] at hs'
  have pos : 0 ≤ √(‖p‖ ^ 2 - R ^ 2) + R * Real.arcsin (R / ‖p‖) :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hR.le (Real.arcsin_nonneg.2 (div_nonneg hR.le ρ0.le)))
  rw [← hs', two_mul, ENNReal.ofReal_add pos pos]
  exact add_le_add v1 (v2.trans v3)

end Roundness
