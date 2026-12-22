import CirclePacking.TurningLines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One leaf, averaged over all directions

A leaf runs from `p` to `q`. Its share of the turning, `Psi α b p q`, is averaged over all directions `α`.

* `round_bound`: at one place at distance `r b` from the middle (`r ≤ 1`), where the leaf is tilted by `τ` against the
  wall, the average is at least `cos τ (J - 4 (1/r - 1)) - 4 d6 τ`. This is where `turning_constant` enters;
* `leaf_main`: the same added up along the leaf. The first term becomes `J b ψ`, where `ψ` is the angle under which
  the leaf is seen from the middle, and the second one is paid by the area between the leaf and the wall.
-/

namespace CirclePacking.Turning

open Real Finset intervalIntegral
open MeasureTheory (volume)

lemma ci {f : ℝ → ℝ} (h : Continuous f) (u v : ℝ) : IntervalIntegrable f volume u v := h.intervalIntegrable u v

/-! ### One place -/

/-- A line at offset `r cos x` in the disk of radius 1 leaves it at polar angle `al r x`, seen from its direction. -/
noncomputable def al (r x : ℝ) : ℝ := arccos (r * cos x)

noncomputable def hl (r x : ℝ) : ℝ := d6 (x - al r x)

lemma al_cont (r : ℝ) : Continuous (al r) := continuous_arccos.comp (by fun_prop)

lemma hl_cont (r : ℝ) : Continuous (hl r) := d6_cont.comp (continuous_id.sub (al_cont r))

lemma al_add_pi (r x : ℝ) : al r (x + π) = π - al r x := by rw [al, cos_add_pi, mul_neg, arccos_neg, al]

lemma al_reflect (r x : ℝ) : al r (π - x) = π - al r x := by rw [al, cos_pi_sub, mul_neg, arccos_neg, al]

lemma al_per (r x : ℝ) : al r (x + 2 * π) = al r x := by rw [al, cos_add_two_pi, al]

lemma hl_per (r x : ℝ) : hl r (x + 2 * π) = hl r x := by
  rw [hl, al_per, show x + 2 * π - al r x = x - al r x + ((6 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift, hl]

lemma hl_reflect (r x : ℝ) : hl r (π - x) = hl r x := by
  rw [hl, al_reflect, show π - x - (π - al r x) = -(x - al r x) by ring, d6_neg, hl]

lemma al_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : al 1 x = x := by rw [al, one_mul, arccos_cos h0 h1]

/-- Once round the circle, from any place and in either sense. -/
lemma round_shift {f : ℝ → ℝ} (h : Function.Periodic f (2 * π)) (a : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), f (a - x) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  have h1 := h.intervalIntegral_add_eq (a - 2 * π) 0
  rw [sub_add_cancel, zero_add] at h1
  rw [integral_comp_sub_left f a, sub_zero, h1]

lemma round_cos (r : ℝ) : ∫ x in (0 : ℝ)..(2 * π), cos x * hl r x = 0 := by
  have h1 := round_shift (f := fun x => cos x * hl r x)
    (fun x => by simp only [cos_add_two_pi, hl_per]) π
  have h2 : ∀ x ∈ Set.uIcc 0 (2 * π), cos (π - x) * hl r (π - x) = -(cos x * hl r x) := by
    intro x _; rw [cos_pi_sub, hl_reflect]; ring
  rw [integral_congr h2, integral_neg] at h1
  linarith

noncomputable def kk (x : ℝ) : ℝ := -sin x * hl 1 x

lemma kk_cont : Continuous kk := by unfold kk; exact continuous_sin.neg.mul (hl_cont 1)

lemma kk_int (u v : ℝ) : IntervalIntegrable kk volume u v := kk_cont.intervalIntegrable u v

/-- Once round the circle, at the wall. -/
lemma kk_total : ∫ x in (0 : ℝ)..(2 * π), kk x = J := by
  have hp := pi_pos
  have h1 : ∫ x in (0 : ℝ)..π, kk x = 0 := by
    have : ∀ x ∈ Set.uIcc 0 π, kk x = (fun _ => (0 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le hp.le] at hx
      have h0 : d6 0 = 0 := le_antisymm (by simpa using d6_le_abs 0) (d6_nonneg 0)
      simp only [kk, hl]
      rw [al_one hx.1 hx.2, sub_self, h0, mul_zero]
    rw [integral_congr this]; simp
  have h2 : ∫ x in π..(2 * π), kk x = ∫ y in (-(π / 2))..(π / 2), d6 (2 * y) * cos y := by
    have e := integral_comp_add_right (a := -(π / 2)) (b := π / 2) kk (3 * π / 2)
    rw [show -(π / 2) + 3 * π / 2 = π by ring, show π / 2 + 3 * π / 2 = 2 * π by ring] at e
    rw [← e]
    refine integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have s1 : sin (y + 3 * π / 2) = -cos y := by
      rw [show y + 3 * π / 2 = y + π / 2 + π by ring, sin_add_pi, sin_add_pi_div_two]
    have s2 : al 1 (y + 3 * π / 2) = π / 2 - y := by
      rw [al, one_mul, show cos (y + 3 * π / 2) = cos (π / 2 - y) by
        rw [show y + 3 * π / 2 = 2 * π - (π / 2 - y) by ring, cos_two_pi_sub]]
      exact arccos_cos (by linarith [hy.2]) (by linarith [hy.1])
    simp only [kk, hl]
    rw [s1, s2, show y + 3 * π / 2 - (π / 2 - y) = 2 * y + ((3 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift]
    ring
  have c : Continuous fun y : ℝ => d6 (2 * y) * cos y :=
    (d6_cont.comp (continuous_const.mul continuous_id)).mul continuous_cos
  have h3 : ∫ y in (-(π / 2))..0, d6 (2 * y) * cos y = ∫ y in (0 : ℝ)..(π / 2), d6 (2 * y) * cos y := by
    have e := integral_comp_neg (a := 0) (b := π / 2) (fun y : ℝ => d6 (2 * y) * cos y)
    rw [neg_zero] at e
    rw [← e]
    refine integral_congr fun y _ => ?_
    simp only [cos_neg]
    rw [show 2 * -y = -(2 * y) by ring, d6_neg]
  rw [← integral_add_adjacent_intervals (kk_int 0 π) (kk_int π (2 * π)), h1, h2,
    ← integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _), h3, zero_add]
  linarith [turning_constant]

lemma quarter {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    ∫ x in (0 : ℝ)..(π / 2), sin x * (al r x - x) ≤ 1 / r - 1 := by
  have hp := pi_pos
  have ac : ∀ r : ℝ, Continuous fun u : ℝ => arccos (r * u) := fun r => continuous_arccos.comp (by fun_prop)
  have sub : ∀ r : ℝ, ∫ x in (0 : ℝ)..(π / 2), sin x * al r x = ∫ u in (0 : ℝ)..1, arccos (r * u) := by
    intro r
    have h := integral_comp_mul_deriv (a := 0) (b := π / 2) (f := cos) (f' := fun x => -sin x)
      (g := fun u => arccos (r * u)) (fun x _ => hasDerivAt_cos x) (continuous_sin.neg.continuousOn) (ac r)
    rw [cos_zero, cos_pi_div_two, integral_symm (0 : ℝ) 1] at h
    have e : ∀ x ∈ Set.uIcc 0 (π / 2), ((fun u => arccos (r * u)) ∘ cos) x * -sin x = -(sin x * al r x) := by
      intro x _; simp only [Function.comp, al]; ring
    rw [integral_congr e, integral_neg] at h
    linarith
  have F : ∫ x in (0 : ℝ)..(π / 2), sin x * x = 1 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => sin x - x * cos x) (fun x _ => ?_)
      ((by fun_prop : Continuous fun x : ℝ => sin x * x).intervalIntegrable _ _)]
    · simp
    · refine ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).congr_deriv ?_
      simp only [id]; ring
  have one : ∫ u in (0 : ℝ)..1, arccos u = 1 := by
    have h := sub 1
    simp only [one_mul] at h
    rw [← h]
    refine Eq.trans (integral_congr fun x hx => ?_) F
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [al_one hx.1 (by linarith [hx.2])]
  have h1 : r * ∫ u in (0 : ℝ)..1, arccos (r * u) = ∫ v in (0 : ℝ)..r, arccos v := by
    rw [mul_integral_comp_mul_left, mul_zero, mul_one]
  have h2 : ∫ v in (0 : ℝ)..r, arccos v ≤ 1 := by
    have c := continuous_arccos
    rw [← one, ← integral_add_adjacent_intervals (c.intervalIntegrable 0 r) (c.intervalIntegrable r 1)]
    linarith [integral_nonneg (μ := volume) r1 fun x _ => arccos_nonneg x]
  have h3 : ∫ u in (0 : ℝ)..1, arccos (r * u) ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
  have e : ∀ x ∈ Set.uIcc 0 (π / 2), sin x * (al r x - x) = sin x * al r x - sin x * x := by intro x _; ring
  have c1 : Continuous fun x => sin x * al r x := continuous_sin.mul (al_cont r)
  have c2 : Continuous fun x => sin x * x := by fun_prop
  rw [integral_congr e, integral_sub (ci c1 _ _) (ci c2 _ _), sub, F]
  linarith

/-- The effect of being at distance `r` from the middle instead of 1. -/
lemma gap {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    ∫ x in (0 : ℝ)..(2 * π), |sin x| * |al r x - al 1 x| ≤ 4 * (1 / r - 1) := by
  have hp := pi_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => |sin x| * |al r x - al 1 x| := ⟨_, rfl⟩
  have gc : Continuous g := by
    rw [hg]; exact continuous_sin.abs.mul ((al_cont r).sub (al_cont 1)).abs
  have gi : ∀ u v, IntervalIntegrable g volume u v := fun u v => gc.intervalIntegrable u v
  have g1 : ∀ x, g (x + π) = g x := by
    intro x; simp only [hg]
    rw [sin_add_pi, abs_neg, al_add_pi, al_add_pi, show π - al r x - (π - al 1 x) = -(al r x - al 1 x) by ring, abs_neg]
  have g2 : ∀ x, g (π - x) = g x := by
    intro x; simp only [hg]
    rw [sin_pi_sub, al_reflect, al_reflect, show π - al r x - (π - al 1 x) = -(al r x - al 1 x) by ring, abs_neg]
  have e1 : ∫ x in π..(2 * π), g x = ∫ x in (0 : ℝ)..π, g x := by
    have h := integral_comp_add_right (a := 0) (b := π) g π
    rw [zero_add, ← two_mul] at h
    rw [← h]; exact integral_congr fun x _ => g1 x
  have e2 : ∫ x in (π / 2)..π, g x = ∫ x in (0 : ℝ)..(π / 2), g x := by
    have h := integral_comp_sub_left (a := 0) (b := π / 2) g π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]; exact integral_congr fun x _ => g2 x
  have e3 : ∫ x in (0 : ℝ)..(π / 2), g x = ∫ x in (0 : ℝ)..(π / 2), sin x * (al r x - x) := by
    refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    have h1 : x ≤ al r x := by
      have : arccos (cos x) ≤ arccos (r * cos x) := arccos_le_arccos (mul_le_of_le_one_left hc r1)
      rwa [arccos_cos hx.1 (by linarith [hx.2])] at this
    simp only [hg]
    rw [al_one hx.1 (by linarith [hx.2]), abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])),
      abs_of_nonneg (by linarith)]
  have q := quarter r0 r1
  rw [← hg, ← integral_add_adjacent_intervals (gi 0 π) (gi π _), e1,
    ← integral_add_adjacent_intervals (gi 0 (π / 2)) (gi (π / 2) π), e2, e3]
  linarith

lemma round_abs (τ : ℝ) : ∫ x in (0 : ℝ)..(2 * π), |sin (x + τ)| = 4 := by
  have hp := pi_pos
  have per : Function.Periodic (fun x => |sin x|) (2 * π) := by intro x; simp only [sin_add_two_pi]
  have h1 := per.intervalIntegral_add_eq τ 0
  rw [zero_add] at h1
  rw [integral_comp_add_right (fun x => |sin x|) τ, zero_add, add_comm (2 * π) τ, h1]
  have c : Continuous fun x => |sin x| := continuous_sin.abs
  have h2 : ∫ x in (0 : ℝ)..π, |sin x| = 2 := by
    have : ∫ x in (0 : ℝ)..π, |sin x| = ∫ x in (0 : ℝ)..π, sin x := by
      refine integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hp.le] at hx
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
    rw [this, integral_sin, cos_zero, cos_pi]; norm_num
  have h3 : ∫ x in π..(2 * π), |sin x| = 2 := by
    have h := integral_comp_add_right (a := 0) (b := π) (fun x => |sin x|) π
    rw [zero_add, ← two_mul] at h
    rw [← h, ← h2]; refine integral_congr fun x _ => ?_
    simp only [sin_add_pi, abs_neg]
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 π) (c.intervalIntegrable π _), h2, h3]; norm_num

/-- One place of a leaf, averaged over all directions. -/
theorem round_bound {r τ : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (hτ : 0 ≤ cos τ) :
    cos τ * (J - 4 * (1 / r - 1)) - 4 * d6 τ ≤
      ∫ x in (0 : ℝ)..(2 * π), -sin (x + τ) * d6 (x + τ - al r x) := by
  have hp := pi_pos
  have err : ∀ s h δ D : ℝ, |δ| ≤ D → s * h - |s| * D ≤ s * (h + δ) := by
    intro s h δ D hd
    have h1 : |s * δ| ≤ |s| * D := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg s)
    linarith [(abs_le.1 h1).1]
  have p : ∀ x ∈ Set.Icc 0 (2 * π), cos τ * (kk x - |sin x| * |al r x - al 1 x|) - sin τ * (cos x * hl r x) -
      |sin (x + τ)| * d6 τ ≤ -sin (x + τ) * d6 (x + τ - al r x) := by
    intro x _
    have h1 : |d6 (x + τ - al r x) - hl r x| ≤ d6 τ := by
      have a1 := d6_add (x - al r x) τ
      have a2 := d6_add (x + τ - al r x) (-τ)
      rw [d6_neg, show x + τ - al r x + -τ = x - al r x by ring] at a2
      rw [show x - al r x + τ = x + τ - al r x by ring] at a1
      rw [hl, abs_le]; constructor <;> linarith
    have h2 : |hl r x - hl 1 x| ≤ |al r x - al 1 x| := by
      have := d6_lip (x - al r x) (x - al 1 x)
      rwa [show x - al r x - (x - al 1 x) = -(al r x - al 1 x) by ring, abs_neg] at this
    have h3 := err (-sin (x + τ)) (hl r x) _ _ h1
    have h4 := err (-sin x) (hl 1 x) _ _ h2
    rw [add_sub_cancel, abs_neg] at h3 h4
    have h5 := mul_le_mul_of_nonneg_left h4 hτ
    have h6 : -sin (x + τ) * hl r x = cos τ * (-sin x * hl r x) - sin τ * (cos x * hl r x) := by
      rw [sin_add]; ring
    unfold kk; linarith
  have c1 : Continuous fun x => kk x - |sin x| * |al r x - al 1 x| :=
    kk_cont.sub (continuous_sin.abs.mul ((al_cont r).sub (al_cont 1)).abs)
  have c2 : Continuous fun x => cos x * hl r x := continuous_cos.mul (hl_cont r)
  have c3 : Continuous fun x => |sin (x + τ)| := by fun_prop
  have c4 : Continuous fun x => |sin x| * |al r x - al 1 x| :=
    continuous_sin.abs.mul ((al_cont r).sub (al_cont 1)).abs
  have c5 : Continuous fun x => -sin (x + τ) * d6 (x + τ - al r x) :=
    (by fun_prop : Continuous fun x => -sin (x + τ)).mul
      (d6_cont.comp ((by fun_prop : Continuous fun x : ℝ => x + τ).sub (al_cont r)))
  have c6 : Continuous fun x => cos τ * (kk x - |sin x| * |al r x - al 1 x|) := c1.const_mul _
  have c7 : Continuous fun x => sin τ * (cos x * hl r x) := c2.const_mul _
  have c8 : Continuous fun x => |sin (x + τ)| * d6 τ := c3.mul_const _
  have c9 : Continuous fun x => cos τ * (kk x - |sin x| * |al r x - al 1 x|) - sin τ * (cos x * hl r x) := c6.sub c7
  have c10 : Continuous fun x => cos τ * (kk x - |sin x| * |al r x - al 1 x|) - sin τ * (cos x * hl r x) -
    |sin (x + τ)| * d6 τ := c9.sub c8
  have m := integral_mono_on (by positivity) (ci c10 0 (2 * π)) (ci c5 0 (2 * π)) p
  rw [integral_sub (ci c9 _ _) (ci c8 _ _), integral_sub (ci c6 _ _) (ci c7 _ _),
    integral_const_mul, integral_const_mul, integral_mul_const, round_cos, round_abs,
    integral_sub (kk_int _ _) (ci c4 _ _), kk_total] at m
  have g := mul_le_mul_of_nonneg_left (gap r0 r1) hτ
  linarith

/-! ### One leaf -/

/-- The direction `v` seen at the place `z`: its angle to the tangent there is `-arctan (dt z v / crs z v)`. -/
lemma dir_at {z v : ℂ} (h : 0 < crs z v) :
    ((Complex.arg v : ℝ) : Real.Angle) = ((Complex.arg z + π / 2 - arctan (dt z v / crs z v) : ℝ) : Real.Angle) ∧
      ‖v‖ * ‖z‖ * cos (arctan (dt z v / crs z v)) = crs z v := by
  have hz : z ≠ 0 := by rintro rfl; simp [crs] at h
  have hv : v ≠ 0 := by rintro rfl; simp [crs] at h
  have hI := mul_ne_zero Complex.I_ne_zero hz
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Complex.arg (v * (starRingEnd ℂ) (Complex.I * z)) := ⟨_, rfl⟩
  have re : (v * (starRingEnd ℂ) (Complex.I * z)).re = crs z v := by simp [crs]; ring
  have im : (v * (starRingEnd ℂ) (Complex.I * z)).im = -dt z v := by simp [dt]; ring
  have hr := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [re]; exact h) :
    0 < (v * (starRingEnd ℂ) (Complex.I * z)).re ∨ v * (starRingEnd ℂ) (Complex.I * z) = 0))
  have ht := Complex.tan_arg (v * (starRingEnd ℂ) (Complex.I * z))
  rw [re, im] at ht
  have e : arctan (dt z v / crs z v) = -τ := by
    rw [show dt z v / crs z v = -(-dt z v / crs z v) by ring, arctan_neg, ← ht, arctan_tan hr.1 hr.2, hτ]
  constructor
  · rw [e, sub_neg_eq_add, Real.Angle.coe_add, hτ,
      Complex.arg_mul_coe_angle hv ((map_ne_zero (starRingEnd ℂ)).2 hI), Complex.arg_conj_coe_angle,
      Complex.arg_mul_coe_angle Complex.I_ne_zero hz, Complex.arg_I, Real.Angle.coe_add]
    abel
  · rw [e, cos_neg, hτ, ← re, ← Complex.norm_mul_cos_arg, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_I,
      one_mul]

/-- One place of a leaf, with the direction of the leaf and the place given as vectors. -/
lemma place {b : ℝ} (b0 : 0 < b) {z v : ℂ} (hzb : ‖z‖ ≤ b) (hN : 0 < crs z v) :
    crs z v / ‖z‖ * (J - 4 * (b / ‖z‖ - 1)) - 4 * ‖v‖ * d6 (arctan (dt z v / crs z v)) ≤
      ∫ α in (0 : ℝ)..(2 * π), pr α v * d6 (Complex.arg v + (-α - π / 2 - arccos (pr α z / b))) := by
  have hz : z ≠ 0 := by rintro rfl; simp [crs] at hN
  have z0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨d1, d2⟩ := dir_at hN
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -arctan (dt z v / crs z v) := ⟨_, rfl⟩
  have hc : cos (arctan (dt z v / crs z v)) = cos τ := by rw [hτ, cos_neg]
  have hd : d6 (arctan (dt z v / crs z v)) = d6 τ := by rw [hτ, d6_neg]
  have c0 : 0 ≤ cos τ := by rw [← hc]; exact (cos_arctan_pos _).le
  rw [sub_eq_add_neg, ← hτ] at d1
  rw [hc] at d2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 d1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => -sin (x + τ) * d6 (x + τ - al (‖z‖ / b) x) := ⟨_, rfl⟩
  have per : Function.Periodic g (2 * π) := by
    intro x; simp only [hg]
    rw [al_per, show x + 2 * π + τ = x + τ + 2 * π by ring, sin_add_two_pi,
      show x + τ + 2 * π - al (‖z‖ / b) x = x + τ - al (‖z‖ / b) x + ((6 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift]
  have e : ∀ α ∈ Set.uIcc 0 (2 * π), pr α v * d6 (Complex.arg v + (-α - π / 2 - arccos (pr α z / b))) =
      ‖v‖ * g (Complex.arg z - α) := by
    intro α _
    have h1 : cos (Complex.arg v - α) = -sin (Complex.arg z - α + τ) := by
      rw [← cos_add_pi_div_two, show Complex.arg v - α = Complex.arg z - α + τ + π / 2 + k * (2 * π) by linarith,
        cos_add_int_mul_two_pi]
    have h2 : arccos (pr α z / b) = al (‖z‖ / b) (Complex.arg z - α) := by rw [al, pr_eq]; congr 1; ring
    rw [pr_eq α v, h1, h2, d6_congr d1]
    simp only [hg]
    rw [show Complex.arg z + π / 2 + τ + (-α - π / 2 - al (‖z‖ / b) (Complex.arg z - α)) =
      Complex.arg z - α + τ - al (‖z‖ / b) (Complex.arg z - α) by ring]
    ring
  have B := round_bound (r := ‖z‖ / b) (τ := τ) (by positivity) ((div_le_one b0).2 hzb) c0
  rw [integral_congr e, integral_const_mul, round_shift per, hg, hd]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left B (norm_nonneg v))
  rw [show crs z v / ‖z‖ = ‖v‖ * cos τ by rw [div_eq_iff z0.ne', ← d2]; ring, one_div_div]
  ring

/-- The point of the side `p q` at the fraction `s`. -/
noncomputable def on (p q : ℂ) (s : ℝ) : ℂ := p + (s : ℂ) * (q - p)

lemma pr_on (α : ℝ) (p q : ℂ) (s : ℝ) : pr α (on p q s) = pr α p + pr α (q - p) * s := by
  simp [pr, on]; ring

lemma swap_cont {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  have k : MeasureTheory.IntegrableOn (Function.uncurry F) (Set.uIcc a b ×ˢ Set.uIcc c d) volume :=
    h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    (k.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

lemma swap_int {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) (a b : ℝ) :
    Continuous fun y => ∫ x in a..b, F x y := by
  have h' : Continuous (Function.uncurry fun y x => F x y) := h.comp continuous_swap
  exact continuous_parametric_intervalIntegral_of_continuous' h' a b

/-- The misalignment at the place `s` of the side `p q`. -/
noncomputable def FF (b : ℝ) (p q : ℂ) (α s : ℝ) : ℝ :=
  pr α (q - p) * d6 (Complex.arg (q - p) + (-α - π / 2 - arccos (pr α (on p q s) / b)))

lemma FF_cont (b : ℝ) (p q : ℂ) : Continuous (Function.uncurry (FF b p q)) := by
  have c1 : Continuous fun x : ℝ × ℝ => pr x.1 (q - p) := by unfold pr; fun_prop
  have c2 : Continuous fun x : ℝ × ℝ => pr x.1 (on p q x.2) / b := by
    simp only [pr_on]; unfold pr; fun_prop
  exact c1.mul (d6_cont.comp (continuous_const.add ((by fun_prop :
    Continuous fun x : ℝ × ℝ => -x.1 - π / 2).sub (continuous_arccos.comp c2))))

lemma Psi_eq (b α : ℝ) (p q : ℂ) : Psi α b p q = ∫ s in (0 : ℝ)..1, FF b p q α s := by
  have h1 := mul_integral_comp_add_mul (a := 0) (b := 1) (f := H α b p q) (c := pr α (q - p)) (d := pr α p)
  rw [mul_zero, add_zero, mul_one, pr_sub, add_sub_cancel, ← pr_sub] at h1
  rw [Psi, ← h1, ← integral_const_mul]
  refine integral_congr fun s _ => ?_
  simp only [FF, H, pr_on]

lemma Psi_cont (b : ℝ) (p q : ℂ) : Continuous fun α => Psi α b p q := by
  have h : ∀ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) → Continuous fun α => ∫ s in (0 : ℝ)..1, F α s :=
    fun F hF => continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  simp only [Psi_eq]
  exact h _ (FF_cont b p q)

/-- Change of the order: first along the leaf, then over the directions. -/
lemma leaf_swap (b : ℝ) (p q : ℂ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ ∫ α in (0 : ℝ)..(2 * π), FF b p q α s) :
    ∫ s in (0 : ℝ)..1, f s ≤ ∫ α in (0 : ℝ)..(2 * π), Psi α b p q := by
  rw [integral_congr fun α _ => Psi_eq b α p q, swap_cont (FF_cont b p q) 0 (2 * π) 0 1]
  exact integral_mono_on zero_le_one (ci hf 0 1) (ci (swap_int (FF_cont b p q) 0 (2 * π)) 0 1) h

lemma ang_lift {p z : ℂ} (hp : p ≠ 0) (hz : z ≠ 0) :
    ((Complex.arg z : ℝ) : Real.Angle) = ((Complex.arg p + ang 0 p z : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_add, ang, sub_zero, sub_zero,
    Complex.arg_mul_coe_angle hz ((map_ne_zero (starRingEnd ℂ)).2 hp), Complex.arg_conj_coe_angle]
  abel

lemma crs_on (p q : ℂ) (s : ℝ) : crs (on p q s) (q - p) = crs p q := by simp [crs, on]; ring

lemma dt_on (p q : ℂ) (s : ℝ) : dt (on p q s) (q - p) = dt p (q - p) + s * nsq (q - p) := by
  simp [dt, on, nsq]; ring

lemma nsq_on (p q : ℂ) (s : ℝ) :
    nsq (on p q s) * nsq (q - p) = crs p q ^ 2 + (dt p (q - p) + s * nsq (q - p)) ^ 2 := by
  rw [← crs_on p q s, ← dt_on]; simp only [nsq, crs, dt]; ring

lemma on_cont (p q : ℂ) : Continuous fun s => nsq (on p q s) := by unfold nsq on; fun_prop

lemma on_pos {p q : ℂ} (h : 0 < crs p q) (s : ℝ) : 0 < nsq (on p q s) := by
  have h1 := nsq_on p q s
  have h2 : 0 < crs p q ^ 2 + (dt p (q - p) + s * nsq (q - p)) ^ 2 := by positivity
  rw [← h1] at h2
  exact pos_of_mul_pos_left h2 (nsq_nonneg _)

/-- The direction of the leaf, seen from the place `s`, turns with this speed. -/
lemma psi_deriv {p q : ℂ} (h : 0 < crs p q) (s : ℝ) :
    HasDerivAt (fun s => arctan ((dt p (q - p) + s * nsq (q - p)) / crs p q)) (crs p q / nsq (on p q s)) s := by
  have l0 : 0 < nsq (q - p) := nsq_pos (sub_ne_zero.2 (by rintro rfl; simp [crs, mul_comm] at h))
  have h1 := (((hasDerivAt_id s).mul_const (nsq (q - p))).const_add (dt p (q - p))).div_const (crs p q)
  refine h1.arctan.congr_deriv ?_
  have h2 := nsq_on p q s
  have h3 := (on_pos h s).ne'
  have h4 : 1 + ((dt p (q - p) + id s * nsq (q - p)) / crs p q) ^ 2 =
      nsq (on p q s) * nsq (q - p) / crs p q ^ 2 := by
    rw [h2]; simp only [id]; field_simp
  rw [h4]; field_simp

/-- The angle under which a leaf is seen from the middle, as an integral. -/
lemma psi_int {p q : ℂ} (h : 0 < crs p q) : ∫ s in (0 : ℝ)..1, crs p q / nsq (on p q s) = ang 0 p q := by
  have hp := pi_pos
  have p0 : p ≠ 0 := by rintro rfl; simp [crs] at h
  have q0 : q ≠ 0 := by rintro rfl; simp [crs] at h
  have l0 : 0 < nsq (q - p) := nsq_pos (sub_ne_zero.2 (by rintro rfl; simp [crs, mul_comm] at h))
  have c : Continuous fun s => crs p q / nsq (on p q s) :=
    continuous_const.div (on_cont p q) fun s => (on_pos h s).ne'
  have d := fun s (_ : s ∈ Set.uIcc (0 : ℝ) 1) => psi_deriv h s
  rw [integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  have e1 : (dt p (q - p) + 1 * nsq (q - p)) / crs p q = dt q (q - p) / crs q (q - p) := by
    congr 1
    · simp only [dt, nsq, Complex.sub_re, Complex.sub_im]; ring
    · simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  have e0 : (dt p (q - p) + 0 * nsq (q - p)) / crs p q = dt p (q - p) / crs p (q - p) := by
    congr 1
    · ring
    · simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  have hp' : 0 < crs p (q - p) := by
    rw [show crs p (q - p) = crs p q by simp only [crs, Complex.sub_re, Complex.sub_im]; ring]; exact h
  have hq' : 0 < crs q (q - p) := by
    rw [show crs q (q - p) = crs p q by simp only [crs, Complex.sub_re, Complex.sub_im]; ring]; exact h
  rw [e1, e0]
  have a1 := (dir_at hp').1
  have a2 := (dir_at hq').1
  have a3 := ang_lift p0 q0
  have a4 : ((arctan (dt q (q - p) / crs q (q - p)) - arctan (dt p (q - p) / crs p (q - p)) : ℝ) : Real.Angle) =
      (ang 0 p q : ℝ) := by
    have a5 := a2.symm.trans a1
    simp only [Real.Angle.coe_add, Real.Angle.coe_sub] at a3 a5 ⊢
    rw [a3] at a5
    have t1 : ∀ a g h x y : Real.Angle, a + g + h - x = a + h - y → x - y = g := by
      intro a g h x y e
      have : x - y - g = -(a + g + h - x) + (a + h - y) := by abel
      rw [e, neg_add_cancel] at this
      exact sub_eq_zero.1 this
    exact t1 _ _ _ _ _ a5
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 a4
  have b1 := arctan_lt_pi_div_two (dt q (q - p) / crs q (q - p))
  have b2 := neg_pi_div_two_lt_arctan (dt q (q - p) / crs q (q - p))
  have b3 := arctan_lt_pi_div_two (dt p (q - p) / crs p (q - p))
  have b4 := neg_pi_div_two_lt_arctan (dt p (q - p) / crs p (q - p))
  obtain ⟨g1, g2⟩ := ang_pos (p := 0) (x := p) (y := q) (by
    rw [show crs (p - 0) (q - 0) = crs p q by rw [sub_zero, sub_zero]]; exact h)
  have k0 : k = 0 := by
    have k1 : (k : ℝ) < 1 := by by_contra hh; push Not at hh; nlinarith
    have k2 : (-1 : ℝ) < k := by by_contra hh; push Not at hh; nlinarith
    have k1' : k < 1 := by exact_mod_cast k1
    have k2' : -1 < k := by exact_mod_cast k2
    omega
  rw [k0] at hk; push_cast at hk; linarith

/-- **One leaf, averaged over all directions.** `g` is a bound for the cost of its tilt. -/
theorem leaf_main {b : ℝ} (hb : 3 ≤ b) {p q : ℂ} (hN : 0 < crs p q)
    (near : ∀ s ∈ Set.Icc (0 : ℝ) 1, b - 2 ≤ ‖on p q s‖ ∧ ‖on p q s‖ ≤ b) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      4 * ‖q - p‖ * d6 (arctan ((dt p (q - p) + s * nsq (q - p)) / crs p q)) ≤ g s) :
    J * (b * ang 0 p q) - (J + 4) * ((b ^ 2 * ang 0 p q - crs p q) / (2 * (b - 1))) - ∫ s in (0 : ℝ)..1, g s ≤
      ∫ α in (0 : ℝ)..(2 * π), Psi α b p q := by
  have b0 : 0 < b := by linarith
  have b1 : 0 < b - 1 := by linarith
  have J0 : 0 < J := by
    obtain ⟨r1, _⟩ := sqrt3_bounds
    obtain ⟨w1, w2⟩ := sqrt2_bounds
    unfold J; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have c : Continuous fun s => crs p q / nsq (on p q s) :=
    continuous_const.div (on_cont p q) fun s => (on_pos hN s).ne'
  obtain ⟨A, hA⟩ : ∃ A, A = J * b - (J + 4) * (b ^ 2 / (2 * (b - 1))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (J + 4) * (crs p q / (2 * (b - 1))) := ⟨_, rfl⟩
  have key := leaf_swap b p q (f := fun s => A * (crs p q / nsq (on p q s)) + B - g s)
    (((c.const_mul A).add continuous_const).sub hg) (fun s hs => by
      obtain ⟨n1, n2⟩ := near s hs
      have r0 : 0 < ‖on p q s‖ := by linarith
      have P := place b0 n2 (v := q - p) (by rw [crs_on]; exact hN)
      rw [crs_on, dt_on] at P
      refine le_trans ?_ P
      have h1 := h s hs
      obtain ⟨r, hr⟩ : ∃ r, r = ‖on p q s‖ := ⟨_, rfl⟩
      rw [nsq_eq]
      rw [← hr] at n1 n2 r0 ⊢
      have h2 : A * (crs p q / r ^ 2) + B ≤ crs p q / r * (J - 4 * (b / r - 1)) := by
        have e : crs p q / r * (J - 4 * (b / r - 1)) - (A * (crs p q / r ^ 2) + B) =
            (J + 4) * (crs p q / r ^ 2) * ((b - r) * (r - (b - 2)) / (2 * (b - 1))) := by
          rw [hA, hB]; field_simp; ring
        have : 0 ≤ (J + 4) * (crs p q / r ^ 2) * ((b - r) * (r - (b - 2)) / (2 * (b - 1))) :=
          mul_nonneg (mul_nonneg (by linarith) (by positivity))
            (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        linarith
      linarith)
  have c1 : Continuous fun s => A * (crs p q / nsq (on p q s)) := c.const_mul A
  have c2 : Continuous fun s => A * (crs p q / nsq (on p q s)) + B := c1.add continuous_const
  rw [integral_sub (ci c2 _ _) (ci hg _ _), integral_add (ci c1 _ _) (ci continuous_const _ _),
    integral_const_mul, psi_int hN, integral_const, sub_zero, one_smul] at key
  refine le_trans (le_of_eq ?_) key
  rw [hA, hB]; field_simp; ring

end CirclePacking.Turning
