import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-!
# Random directions in space

A random direction is the direction of a random point `n` of the unit ball. All probabilities are volumes of parts of
the ball. Space is written as `ℝ × ℂ`, with an axis and a plane perpendicular to it, and a suitable rotation brings
two given vectors into the plane (`frame`).

* `cap_vol`: a cap, `n · e > c ‖n‖`;
* `opposite_vol`: two vectors at angle `θ` are on opposite sides of a random plane with probability `θ/π`;
* `separate_vol`: two points of the sphere at angle `θ` are separated by a random circle of angular radius `ρ` with
  probability at most `θ sin ρ / π`.
-/

namespace CirclePacking.Sphere

open Real MeasureTheory Set

/-- Space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Space, as an axis and a plane. -/
abbrev W := WithLp 2 (ℝ × ℂ)

def mk (u : ℝ) (z : ℂ) : W := WithLp.toLp 2 (u, z)

lemma inner_W (a b : W) : inner ℝ a b = a.fst * b.fst + (a.snd.re * b.snd.re + a.snd.im * b.snd.im) := by
  rw [WithLp.prod_inner_apply, Complex.inner]
  simp [Complex.mul_re]; ring

lemma norm_W (a : W) : ‖a‖ ^ 2 = a.fst ^ 2 + ‖a.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp

lemma norm_mk (u : ℝ) (z : ℂ) : ‖mk u z‖ = √(u ^ 2 + ‖z‖ ^ 2) := by
  rw [← sqrt_sq (norm_nonneg (mk u z)), norm_W]; rfl

lemma finrank_W : Module.finrank ℝ W = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Complex.finrank_real_complex]

lemma exists_iso : Nonempty (E ≃ₗᵢ[ℝ] W) :=
  ⟨((stdOrthonormalBasis ℝ W).reindex (finCongr finrank_W)).repr.symm⟩

/-- A rotation that brings `e` to the axis. -/
lemma axis (e : E) : ∃ φ : E ≃ₗᵢ[ℝ] W, φ e = mk ‖e‖ 0 := by
  obtain ⟨φ⟩ := exists_iso
  have h : ‖φ e‖ = ‖mk ‖e‖ 0‖ := by
    rw [φ.norm_map, norm_mk, norm_zero, zero_pow two_ne_zero, add_zero, sqrt_sq (norm_nonneg e)]
  exact ⟨φ.trans (Submodule.reflection (ℝ ∙ (φ e - mk ‖e‖ 0))ᗮ), Submodule.reflection_sub h⟩

/-- A rotation that brings `a` and `b` to the plane, with `a` in the direction of 1. -/
lemma frame (a b : E) : ∃ φ : E ≃ₗᵢ[ℝ] W, φ a = mk 0 (‖a‖ : ℂ) ∧
    φ b = mk 0 ((‖b‖ : ℂ) * (cos (InnerProductGeometry.angle a b) +
      sin (InnerProductGeometry.angle a b) * Complex.I)) := by
  obtain ⟨φ⟩ := exists_iso
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = InnerProductGeometry.angle a b := ⟨_, rfl⟩
  rw [← hθ]
  obtain ⟨a', ha'⟩ : ∃ a', a' = mk 0 (‖a‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = mk 0 ((‖b‖ : ℂ) * (cos θ + sin θ * Complex.I)) := ⟨_, rfl⟩
  have na : ‖φ a‖ = ‖a'‖ := by
    rw [φ.norm_map, ha', norm_mk]; simp
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ.trans (Submodule.reflection (ℝ ∙ (φ a - a'))ᗮ) := ⟨_, rfl⟩
  have ψa : ψ a = a' := by rw [hψ]; exact Submodule.reflection_sub na
  have nb : ‖ψ b‖ = ‖b'‖ := by
    have e : ‖(cos θ + sin θ * Complex.I : ℂ)‖ = 1 := by
      rw [Complex.norm_add_mul_I]; simp
    rw [ψ.norm_map, hb', norm_mk, norm_mul, e]; simp
  have orth : inner ℝ (ψ b - b') a' = 0 := by
    have h1 : inner ℝ (ψ b) a' = ‖a‖ * ‖b‖ * cos θ := by
      rw [← ψa, ψ.inner_map_map, real_inner_comm, hθ, mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    have h2 : inner ℝ b' a' = ‖a‖ * ‖b‖ * cos θ := by
      rw [inner_W, ha', hb']; simp [mk, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    rw [inner_sub_left, h1, h2, sub_self]
  refine ⟨ψ.trans (Submodule.reflection (ℝ ∙ (ψ b - b'))ᗮ), ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, ψa, ← ha']
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact orth
  · rw [← hb']; exact Submodule.reflection_sub nb

/-! ### Volumes in cylinder coordinates -/

lemma vol_iso (φ : E ≃ₗᵢ[ℝ] W) {S : Set (ℝ × ℂ)} (hS : MeasurableSet S) :
    volume {n : E | WithLp.ofLp (φ n) ∈ S} = volume S := by
  have h1 := (WithLp.volume_preserving_ofLp ℝ ℂ).comp φ.measurePreserving
  exact h1.measure_preimage hS.nullMeasurableSet

/-- The volume of a plane set in polar coordinates. -/
lemma vol_polar {A : Set ℂ} (hA : MeasurableSet A) :
    volume A = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      volume {φ ∈ Ioo (-π) π | Complex.polarCoord.symm (r, φ) ∈ A} := by
  have m : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * (cos p.2 + sin p.2 * Complex.I) := by
      ext p; rw [Complex.polarCoord_symm_apply]
    rw [this]; fun_prop
  rw [← lintegral_indicator_one hA, ← Complex.lintegral_comp_polarCoord_symm]
  rw [show _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod]
  · refine lintegral_congr fun r => ?_
    simp only [smul_eq_mul]
    rw [lintegral_const_mul _ (by
      exact (measurable_one.indicator hA).comp (m.comp (measurable_const.prodMk measurable_id)))]
    congr 1
    have : ∀ φ : ℝ, A.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm (r, φ)) =
        {φ : ℝ | Complex.polarCoord.symm (r, φ) ∈ A}.indicator 1 φ := fun φ => rfl
    have mA : MeasurableSet {φ : ℝ | Complex.polarCoord.symm (r, φ) ∈ A} :=
      (m.comp (measurable_const.prodMk measurable_id)) hA
    simp only [this]
    rw [lintegral_indicator_one mA, Measure.restrict_apply mA, inter_comm]; rfl
  · refine Measurable.aemeasurable ?_
    exact (measurable_fst.ennreal_ofReal).mul ((measurable_one.indicator hA).comp m)

/-- If, on every circle around the axis, the set `S` takes up at most the angle `L`, its volume is at most the share
`L / 2π` of any set `T` that contains it and is round. -/
lemma slice_le {S T : Set (ℝ × ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T) (sub : S ⊆ T)
    (round : ∀ u z, (u, z) ∈ T ↔ (u, (‖z‖ : ℂ)) ∈ T) {L : ℝ}
    (hL : ∀ u r, 0 < r → volume {φ ∈ Ioo (-π) π | (u, Complex.polarCoord.symm (r, φ)) ∈ S} ≤ ENNReal.ofReal L) :
    volume S * ENNReal.ofReal (2 * π) ≤ ENNReal.ofReal L * volume T := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, Measure.prod_apply hT,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hS), ← lintegral_const_mul _ (measurable_measure_prodMk_left hT)]
  refine lintegral_mono fun u => ?_
  have mS : MeasurableSet (Prod.mk u ⁻¹' S) := measurable_prodMk_left hS
  have mT : MeasurableSet (Prod.mk u ⁻¹' T) := measurable_prodMk_left hT
  rw [vol_polar mS, vol_polar mT, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have key : ∀ φ : ℝ, (u, Complex.polarCoord.symm (r, φ)) ∈ T ↔ (u, (r : ℂ)) ∈ T := by
    intro φ; rw [round u (Complex.polarCoord.symm (r, φ)), Complex.norm_polarCoord_symm, abs_of_pos hr]
  by_cases h : (u, (r : ℂ)) ∈ T
  · have e : {φ ∈ Ioo (-π) π | Complex.polarCoord.symm (r, φ) ∈ Prod.mk u ⁻¹' T} = Ioo (-π) π := by
      ext φ; simp only [mem_ofPred_eq, mem_preimage, key, h, and_true]
    rw [e, Real.volume_Ioo, show π - -π = 2 * π by ring]
    calc _ = ENNReal.ofReal r * (volume {φ ∈ Ioo (-π) π | (u, Complex.polarCoord.symm (r, φ)) ∈ S} *
          ENNReal.ofReal (2 * π)) := by rw [mul_assoc]; rfl
      _ ≤ ENNReal.ofReal r * (ENNReal.ofReal L * ENNReal.ofReal (2 * π)) := by gcongr; exact hL u r hr
      _ = _ := by ring
  · have e : {φ ∈ Ioo (-π) π | Complex.polarCoord.symm (r, φ) ∈ Prod.mk u ⁻¹' S} = ∅ := by
      ext φ; simp only [mem_ofPred_eq, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro _ h'; exact h ((key φ).1 (sub h'))
    rw [e]; simp

/-! ### Caps -/

lemma cap_integral {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (h : c ^ 2 + s ^ 2 = 1) :
    ∫ r in (0 : ℝ)..s, r * (√(1 - r ^ 2) - c * r / s) = (1 - c) / 3 := by
  have s1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  have cont : Continuous fun r : ℝ => r * (√(1 - r ^ 2) - c * r / s) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le
    (f := fun r => -((1 - r ^ 2) * √(1 - r ^ 2)) / 3 - c * r ^ 3 / (3 * s)) (by fun_prop) (fun r hr => ?_)
    (cont.intervalIntegrable _ _)]
  · have e : √(1 - s ^ 2) = c := by rw [show 1 - s ^ 2 = c ^ 2 by linarith]; exact sqrt_sq hc
    rw [e]; simp only [zero_pow two_ne_zero, sub_zero, sqrt_one]
    field_simp
    ring
  · have p : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have q : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 p).ne'
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_sub 1
    have h2 := h1.sqrt p.ne'
    have h3 := ((h1.mul h2).neg.div_const 3).sub (((hasDerivAt_id r).pow 3).const_mul c |>.div_const (3 * s))
    refine h3.congr_deriv ?_
    have q2 := sq_sqrt p.le
    simp only [id]
    field_simp
    push_cast
    linear_combination (-1 * s * r) * q2

/-- A cap of the unit ball, as a cone, in cylinder coordinates. -/
def capS (c : ℝ) : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1}

lemma capS_meas (c : ℝ) : MeasurableSet (capS c) := by
  have h1 : Measurable fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
  have h2 : Measurable fun p : ℝ × ℂ => c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_fst)

lemma capS_slice {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (h : c ^ 2 + s ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r) :
    {u : ℝ | u ^ 2 + r ^ 2 < 1 ∧ c * √(u ^ 2 + r ^ 2) < u} = Ioo (c * r / s) (√(1 - r ^ 2)) := by
  ext u
  simp only [mem_ofPred_eq, mem_Ioo]
  have k : 0 ≤ u ^ 2 + r ^ 2 := by positivity
  have h1 : 0 ≤ c * r / s := by positivity
  constructor
  · rintro ⟨a, b⟩
    have u0 : 0 < u := lt_of_le_of_lt (by positivity) b
    refine ⟨?_, (lt_sqrt u0.le).2 (by linarith)⟩
    rw [div_lt_iff₀ hs]
    have b2 : (c * √(u ^ 2 + r ^ 2)) ^ 2 < u ^ 2 := pow_lt_pow_left₀ b (by positivity) two_ne_zero
    rw [mul_pow, sq_sqrt k] at b2
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    nlinarith
  · rintro ⟨a, b⟩
    have u0 : 0 < u := lt_of_le_of_lt h1 a
    have b2 := (lt_sqrt u0.le).1 b
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ hs] at a
    have a2 := pow_lt_pow_left₀ a (by positivity) two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 u0.le ?_
    rw [mul_pow, sq_sqrt k]
    nlinarith

lemma capS_vol {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) : volume (capS c) = ENNReal.ofReal (2 * π / 3 * (1 - c)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - c ^ 2) := ⟨_, rfl⟩
  have p : 0 < 1 - c ^ 2 := by nlinarith
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.2 p
  have h : c ^ 2 + s ^ 2 = 1 := by rw [hs, sq_sqrt p.le]; ring
  have hp := pi_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun r => r * (√(1 - r ^ 2) - c * r / s) := ⟨_, rfl⟩
  have gc : Continuous g := by rw [hg]; fun_prop
  -- beyond `s` the slices are empty
  have big : ∀ r, s ≤ r → √(1 - r ^ 2) - c * r / s ≤ 0 := by
    intro r hr
    have h1 : √(1 - r ^ 2) ≤ c := by
      rw [← sqrt_sq hc]; exact sqrt_le_sqrt (by nlinarith)
    have h2 : c ≤ c * r / s := by rw [le_div_iff₀ s0]; exact mul_le_mul_of_nonneg_left hr hc
    linarith
  have small : ∀ r, 0 ≤ r → r ≤ s → 0 ≤ √(1 - r ^ 2) - c * r / s := by
    intro r h0 hr
    have h1 : c ≤ √(1 - r ^ 2) := by
      rw [← sqrt_sq hc]; exact sqrt_le_sqrt (by nlinarith)
    have h2 : c * r / s ≤ c := by rw [div_le_iff₀ s0]; exact mul_le_mul_of_nonneg_left hr hc
    linarith
  have e1 : volume (capS c) = ∫⁻ z : ℂ, ENNReal.ofReal (√(1 - ‖z‖ ^ 2) - c * ‖z‖ / s) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (capS_meas c)]
    refine lintegral_congr fun z => ?_
    have := capS_slice hc s0 h (norm_nonneg z)
    rw [show (fun u : ℝ => (u, z)) ⁻¹' capS c = {u : ℝ | u ^ 2 + ‖z‖ ^ 2 < 1 ∧ c * √(u ^ 2 + ‖z‖ ^ 2) < u} from rfl, this,
      Real.volume_Ioo]
  have e2 : ∀ q ∈ _root_.polarCoord.target, ENNReal.ofReal q.1 • ENNReal.ofReal (√(1 - ‖Complex.polarCoord.symm q‖ ^ 2) -
      c * ‖Complex.polarCoord.symm q‖ / s) = ENNReal.ofReal (g q.1) := by
    intro q hq
    have q0 : 0 < q.1 := hq.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos q0, smul_eq_mul, ← ENNReal.ofReal_mul q0.le, hg]
  have mt : MeasurableSet _root_.polarCoord.target := _root_.polarCoord.open_target.measurableSet
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, setLIntegral_congr_fun mt e2,
    show _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have e3 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) = ENNReal.ofReal ((1 - c) / 3) := by
    rw [← Ioc_union_Ioi_eq_Ioi s0.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have z : ∫⁻ r in Ioi s, ENNReal.ofReal (g r) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun r hr => ?_, lintegral_zero]
      rw [ENNReal.ofReal_eq_zero, hg]
      have hr : s < r := hr
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (big r hr.le)
    rw [z, add_zero, ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le s0.le]
    · rw [hg]; exact congrArg _ (cap_integral hc s0 h)
    · exact (gc.intervalIntegrable 0 s).1
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
      rw [hg]; exact mul_nonneg hr.1.le (small r hr.1.le hr.2)
  rw [e3, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma inner_axis (u : ℝ) (z : ℂ) (t : ℝ) : inner ℝ (mk u z) (mk t 0) = u * t := by
  rw [inner_W]; simp [mk]

/-- **Caps.** -/
theorem cap_vol {e : E} (he : e ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    volume {n : E | ‖n‖ < 1 ∧ c * ‖n‖ * ‖e‖ < inner ℝ n e} = ENNReal.ofReal (2 * π / 3 * (1 - c)) := by
  obtain ⟨φ, hφ⟩ := axis e
  have e0 : 0 < ‖e‖ := norm_pos_iff.2 he
  rw [← capS_vol hc hc1, ← vol_iso φ (capS_meas c)]
  congr 1; ext n
  obtain ⟨u, z, hn⟩ : ∃ u z, φ n = mk u z := ⟨(φ n).fst, (φ n).snd, rfl⟩
  have h1 : ‖n‖ = √(u ^ 2 + ‖z‖ ^ 2) := by rw [← φ.norm_map, hn, norm_mk]
  have h2 : inner ℝ n e = u * ‖e‖ := by rw [← φ.inner_map_map, hn, hφ, inner_axis]
  simp only [mem_ofPred_eq, h1, h2, hn, capS, mk]
  rw [sqrt_lt' one_pos, one_pow]
  exact and_congr_right fun _ => mul_lt_mul_iff_left₀ e0

/-! ### Two vectors -/

/-- The part of the ball that is not too close to the axis. -/
def ringS (c : ℝ) : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) < ‖p.2‖}

lemma ringS_meas (c : ℝ) : MeasurableSet (ringS c) := by
  have h1 : Measurable fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
  have h2 : Measurable fun p : ℝ × ℂ => c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 (by fun_prop))

lemma ball_vol : volume {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} = ENNReal.ofReal (4 * π / 3) := by
  obtain ⟨φ⟩ := exists_iso
  have m : MeasurableSet {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} := measurableSet_lt (by fun_prop) measurable_const
  rw [← vol_iso φ m]
  have : {n : E | WithLp.ofLp (φ n) ∈ {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}} = Metric.ball 0 1 := by
    ext n
    have := norm_W (φ n)
    rw [φ.norm_map] at this
    simp only [mem_ofPred_eq, mem_ball_zero_iff]
    change (φ n).fst ^ 2 + ‖(φ n).snd‖ ^ 2 < 1 ↔ _
    rw [← this]; exact sq_lt_one_iff₀ (norm_nonneg n)
  rw [this, EuclideanSpace.volume_ball_fin_three]
  simp; ring_nf

/-- The ring has at most the share `s` of the ball. -/
lemma ringS_vol {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (h : c ^ 2 + s ^ 2 = 1) :
    volume (ringS c) ≤ ENNReal.ofReal (4 * π / 3 * s) := by
  have hp := pi_pos
  rcases hc.eq_or_lt with rfl | c0
  · have s1 : s = 1 := by nlinarith
    rw [s1, mul_one, ← ball_vol]; exact measure_mono fun p hp => hp.1
  have s1 : s < 1 := by nlinarith
  -- the two caps around the axis
  have m1 := capS_meas s
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℂ → ℝ × ℂ, f = Prod.map Neg.neg id := ⟨_, rfl⟩
  have mf : MeasurePreserving f := by
    rw [hf]; exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have m2 : MeasurableSet (f ⁻¹' capS s) := mf.measurable m1
  have v2 : volume (f ⁻¹' capS s) = ENNReal.ofReal (2 * π / 3 * (1 - s)) := by
    rw [mf.measure_preimage m1.nullMeasurableSet, capS_vol hs.le s1]
  have d1 : Disjoint (capS s) (f ⁻¹' capS s) := by
    rw [Set.disjoint_left]; rintro ⟨u, z⟩ h1 h2
    have a1 : 0 < u := lt_of_le_of_lt (by positivity) h1.2
    have a2 : 0 < -u := by rw [hf] at h2; exact lt_of_le_of_lt (by positivity) h2.2
    linarith
  have d2 : Disjoint (ringS c) (capS s ∪ f ⁻¹' capS s) := by
    rw [Set.disjoint_left]; rintro ⟨u, z⟩ h1 h2
    have k : 0 ≤ u ^ 2 + ‖z‖ ^ 2 := by positivity
    have a1 := pow_lt_pow_left₀ h1.2 (by positivity) two_ne_zero
    have a2 : s ^ 2 * (u ^ 2 + ‖z‖ ^ 2) < u ^ 2 := by
      rcases h2 with h2 | h2
      · have := pow_lt_pow_left₀ h2.2 (by positivity) two_ne_zero
        rwa [mul_pow, sq_sqrt k] at this
      · rw [hf] at h2
        have h3 : s * √((-u) ^ 2 + ‖z‖ ^ 2) < -u := h2.2
        have := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
        rwa [neg_sq, mul_pow, sq_sqrt k] at this
    simp only at a1
    rw [mul_pow, sq_sqrt k] at a1
    nlinarith
  have tot : volume (ringS c) + (ENNReal.ofReal (2 * π / 3 * (1 - s)) + ENNReal.ofReal (2 * π / 3 * (1 - s))) ≤
      ENNReal.ofReal (4 * π / 3) := by
    rw [← ball_vol]
    nth_rw 2 [← v2]
    rw [← capS_vol hs.le s1, ← measure_union d1 m2, ← measure_union d2 (m1.union m2)]
    refine measure_mono ?_
    rintro ⟨u, z⟩ (h1 | h1 | h1)
    · exact h1.1
    · exact h1.1
    · rw [hf] at h1
      have := h1.1
      simpa using this
  have fin : volume (ringS c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans tot)
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at tot
  obtain ⟨v, hv⟩ : ∃ v, v = (volume (ringS c)).toReal := ⟨_, rfl⟩
  have hv' : volume (ringS c) = ENNReal.ofReal v := by rw [hv, ENNReal.ofReal_toReal fin]
  have v0 : 0 ≤ v := by rw [hv]; exact ENNReal.toReal_nonneg
  rw [hv', ← ENNReal.ofReal_add v0 (by nlinarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at tot
  rw [hv']; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma inner_plane (u : ℝ) (z : ℂ) (a : ℂ) : inner ℝ (mk u z) (mk 0 a) = z.re * a.re + z.im * a.im := by
  rw [inner_W]; simp [mk]

/-- **Two points and a random circle.** A circle of angular radius `arccos c` around a random direction contains `x`
and not `y` with probability at most `θ s / (2π)`, where `θ` is the angle between them. -/
theorem separate_vol {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (h : c ^ 2 + s ^ 2 = 1) :
    volume {n : E | ‖n‖ < 1 ∧ c * ‖n‖ * ‖x‖ < inner ℝ n x ∧ inner ℝ n y ≤ c * ‖n‖ * ‖y‖} ≤
      ENNReal.ofReal (2 * s / 3 * InnerProductGeometry.angle x y) := by
  have hp := pi_pos
  obtain ⟨φ, hφx, hφy⟩ := frame x y
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = InnerProductGeometry.angle x y := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact InnerProductGeometry.angle_nonneg x y
  have θ1 : θ ≤ π := by rw [hθ]; exact InnerProductGeometry.angle_le_pi x y
  rw [← hθ] at hφy ⊢
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have y0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℂ), S = {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) < p.2.re ∧
    p.2.re * cos θ + p.2.im * sin θ ≤ c * √(p.1 ^ 2 + ‖p.2‖ ^ 2)} := ⟨_, rfl⟩
  have mS : MeasurableSet S := by
    have h1 : Measurable fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
    have h2 : Measurable fun p : ℝ × ℂ => c * √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℂ => p.2.re := Complex.measurable_re.comp measurable_snd
    have h4 : Measurable fun p : ℝ × ℂ => p.2.im := Complex.measurable_im.comp measurable_snd
    rw [hS]
    exact (measurableSet_lt h1 measurable_const).inter ((measurableSet_lt h2 h3).inter
      (measurableSet_le ((h3.mul_const _).add (h4.mul_const _)) h2))
  have e1 : {n : E | ‖n‖ < 1 ∧ c * ‖n‖ * ‖x‖ < inner ℝ n x ∧ inner ℝ n y ≤ c * ‖n‖ * ‖y‖} =
      {n : E | WithLp.ofLp (φ n) ∈ S} := by
    ext n
    obtain ⟨u, z, hn⟩ : ∃ u z, φ n = mk u z := ⟨(φ n).fst, (φ n).snd, rfl⟩
    have h1 : ‖n‖ = √(u ^ 2 + ‖z‖ ^ 2) := by rw [← φ.norm_map, hn, norm_mk]
    have h2 : inner ℝ n x = z.re * ‖x‖ := by rw [← φ.inner_map_map, hn, hφx, inner_plane]; simp
    have h3 : inner ℝ n y = (z.re * cos θ + z.im * sin θ) * ‖y‖ := by
      rw [← φ.inner_map_map, hn, hφy, inner_plane]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    simp only [mem_ofPred_eq, h1, h2, h3, hn, hS, mk]
    rw [sqrt_lt' one_pos, one_pow]
    exact and_congr_right fun _ => and_congr (mul_lt_mul_iff_left₀ x0) (mul_le_mul_iff_left₀ y0)
  rw [e1, vol_iso φ mS]
  have sl := slice_le (S := S) (T := ringS c) mS (ringS_meas c) (by
      rintro ⟨u, z⟩ hz; rw [hS] at hz
      exact ⟨hz.1, lt_of_lt_of_le hz.2.1 (Complex.re_le_norm z)⟩)
    (by intro u z; simp [ringS]) (L := θ) (by
      intro u r hr
      have : {φ ∈ Ioo (-π) π | (u, Complex.polarCoord.symm (r, φ)) ∈ S} ⊆
          Ioc (-arccos (c * √(u ^ 2 + r ^ 2) / r)) (θ - arccos (c * √(u ^ 2 + r ^ 2) / r)) := by
        rintro φ ⟨⟨f1, f2⟩, hφ⟩
        rw [hS] at hφ
        obtain ⟨_, g1, g2⟩ := hφ
        have nr : ‖Complex.polarCoord.symm (r, φ)‖ = r := by rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
        have re : (Complex.polarCoord.symm (r, φ)).re = r * cos φ := by
          rw [Complex.polarCoord_symm_apply]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        have im : (Complex.polarCoord.symm (r, φ)).im = r * sin φ := by
          rw [Complex.polarCoord_symm_apply]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        simp only [nr, re, im] at g1 g2
        obtain ⟨k, hk⟩ : ∃ k, k = c * √(u ^ 2 + r ^ 2) / r := ⟨_, rfl⟩
        have hk' : c * √(u ^ 2 + r ^ 2) = r * k := by rw [hk]; field_simp
        have k0 : 0 ≤ k := by rw [hk]; positivity
        rw [hk'] at g1 g2
        have g1 : k < cos φ := lt_of_mul_lt_mul_left g1 hr.le
        have g2 : cos (φ - θ) ≤ k := by
          rw [cos_sub]
          refine le_of_mul_le_mul_left ?_ hr
          linarith
        rw [← hk]
        have k1 : k < 1 := lt_of_lt_of_le g1 (cos_le_one φ)
        have β1 : arccos k ≤ π / 2 := arccos_le_pi_div_two.2 k0
        have β0 : 0 < arccos k := arccos_pos.2 k1
        have a1 : |φ| < arccos k := by
          rw [← cos_abs] at g1
          have := arccos_cos (abs_nonneg φ) (abs_le.2 ⟨by linarith, by linarith⟩)
          rw [← this]; exact arccos_lt_arccos (by linarith) g1 (cos_le_one _)
        obtain ⟨a2, a3⟩ := abs_lt.1 a1
        refine ⟨a2, ?_⟩
        by_contra hh
        push Not at hh
        have a4 : |φ - θ| < arccos k := abs_lt.2 ⟨by linarith, by linarith⟩
        have a5 : k < cos (φ - θ) := by
          rw [← cos_abs, ← cos_arccos (by linarith : -1 ≤ k) k1.le]
          exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi k) a4
        linarith
      refine (measure_mono this).trans (le_of_eq ?_)
      rw [Real.volume_Ioc]; congr 1; ring)
  have r1 := ringS_vol hc hs h
  have h2 : volume S * ENNReal.ofReal (2 * π) ≤ ENNReal.ofReal (2 * s / 3 * θ) * ENNReal.ofReal (2 * π) := by
    refine sl.trans ((mul_le_mul_right r1 _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul θ0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hp) ENNReal.ofReal_ne_top).1 h2

/-- **Two vectors and a random plane.** -/
theorem opposite_vol {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    volume {n : E | ‖n‖ < 1 ∧ 0 < inner ℝ n a ∧ inner ℝ n b ≤ 0} =
      ENNReal.ofReal (2 / 3 * InnerProductGeometry.angle a b) := by
  have hp := pi_pos
  have θ0 := InnerProductGeometry.angle_nonneg a b
  have θ1 := InnerProductGeometry.angle_le_pi a b
  have h1 := separate_vol ha hb (c := 0) (s := 1) le_rfl one_pos (by norm_num)
  have h2 := separate_vol ha (neg_ne_zero.2 hb) (c := 0) (s := 1) le_rfl one_pos (by norm_num)
  have h3 := cap_vol ha (c := 0) le_rfl one_pos
  rw [InnerProductGeometry.angle_neg_right] at h2
  simp only [zero_mul, inner_neg_right, Left.neg_nonpos_iff, mul_one, sub_zero] at h1 h2 h3
  refine le_antisymm h1 ?_
  have h4 : ENNReal.ofReal (2 * π / 3) ≤ volume {n : E | ‖n‖ < 1 ∧ 0 < inner ℝ n a ∧ inner ℝ n b ≤ 0} +
      ENNReal.ofReal (2 / 3 * (π - InnerProductGeometry.angle a b)) := by
    rw [← h3]
    refine le_trans ?_ (add_le_add_right h2 _)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    rintro n ⟨n1, n2⟩
    rcases le_total (inner ℝ n b) 0 with h | h
    · exact Or.inl ⟨n1, n2, h⟩
    · exact Or.inr ⟨n1, n2, h⟩
  rw [show 2 * π / 3 = 2 / 3 * InnerProductGeometry.angle a b + 2 / 3 * (π - InnerProductGeometry.angle a b) by ring,
    ENNReal.ofReal_add (by positivity) (by nlinarith)] at h4
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4

end CirclePacking.Sphere
