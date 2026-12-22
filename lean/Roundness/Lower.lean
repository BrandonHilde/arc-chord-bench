import Roundness.Around
import Roundness.Touch

/-!
# Every closed convex surface has a pair with arc / chord above 1.26, and above 1.356 in space

`lower_bound`: the boundary of a compact convex body in dimension `N ≥ 1` has two points such that
every curve between them on the boundary is at least `low N` times as long as their straight
distance, where `low N = cos α + α sin α` with `sin α = √((N + 1) / (2 N))`.
-/

open Set

namespace Roundness

/-- The angle in the lower limit. -/
noncomputable def ang (N : ℕ) : ℝ := Real.arcsin √((N + 1) / (2 * N))

/-- The lower limit in dimension `N`. -/
noncomputable def low (N : ℕ) : ℝ := Real.cos (ang N) + ang N * Real.sin (ang N)

/-- `cos β + β sin β` grows with `β` up to a right angle. -/
theorem grow : MonotoneOn (fun β : ℝ => Real.cos β + β * Real.sin β) (Icc 0 (Real.pi / 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun β : ℝ => Real.cos β + β * Real.sin β) (x * Real.cos x) x := by
    intro x
    refine ((Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))).congr_deriv ?_
    simp only [id]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  exact mul_nonneg hx.1.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hx.1, Real.pi_pos]) hx.2.le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lower limit for every convex surface.** `N` is the dimension of the space. -/
theorem lower_bound {N : ℕ} (hN : 1 ≤ N) (hE : Module.finrank ℝ E = N) {K : Set E}
    (conv : Convex ℝ K) (comp : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      ∀ c : ℝ → E, ContinuousOn c (Icc 0 1) → c 0 = p → c 1 = q →
        (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier K) →
        ENNReal.ofReal (low N * ‖q - p‖) ≤ eVariationOn c (Icc 0 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨o, R, R0, ball, side⟩ := largest_ball comp hi
  have cT : IsClosed (touch K o R) := by
    have h1 : IsClosed {u : E | ‖u‖ = 1} := isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed {u : E | o + R • u ∈ frontier K} :=
      isClosed_frontier.preimage (by fun_prop : Continuous fun u : E => o + R • u)
    exact h1.inter h2
  obtain ⟨u, hu, w, hw, huw⟩ := wide_pair cT (fun u hu => hu.1) (by omega) side
  rw [hE] at huw
  obtain ⟨p, p1, p2, Rp, pR⟩ := opposite conv comp R0 (k := 1 / N) (by positivity) ball hu hw
    (by rw [← neg_div]; exact huw)
  have ρ0 : 0 < ‖p‖ := R0.trans_le Rp
  refine ⟨o + p, p1, o - p, p2, ?_, ?_⟩
  · intro h
    have h1 : p + p = 0 := by
      have : (o + p) - (o - p) = 0 := sub_eq_zero.2 h
      rwa [add_sub_sub_cancel] at this
    have h2 : p = 0 := by
      rw [← two_smul ℝ p] at h1
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
    rw [h2, norm_zero] at ρ0
    exact lt_irrefl _ ρ0
  intro c hc c0 c1 hf
  have go := around R0 Rp (γ := fun t => c t - o) (hc.sub continuousOn_const)
    (by simp [c0]) (by simp [c1]) (fun t ht => by
      by_contra h
      push Not at h
      refine (hf t ht).2 (interior_mono ball ?_)
      rw [interior_closedBall o R0.ne', Metric.mem_ball, dist_eq_norm]
      exact h)
  have ev : eVariationOn (fun t => c t - o) (Icc 0 1) = eVariationOn c (Icc 0 1) := by
    unfold eVariationOn
    simp only [edist_sub_right]
  rw [ev] at go
  refine (ENNReal.ofReal_le_ofReal ?_).trans go
  -- compare the numbers
  set β := Real.arcsin (R / ‖p‖) with hβ
  have q0 : 0 < R / ‖p‖ := div_pos R0 ρ0
  have q1 : R / ‖p‖ ≤ 1 := (div_le_one ρ0).2 Rp
  have sβ : Real.sin β = R / ‖p‖ := Real.sin_arcsin (by linarith) q1
  have β1 : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have β0 : 0 ≤ β := Real.arcsin_nonneg.2 q0.le
  have cβ : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) β1
  have R1 : ‖p‖ * Real.sin β = R := by rw [sβ]; field_simp
  have root : √(‖p‖ ^ 2 - R ^ 2) = ‖p‖ * Real.cos β := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity), ← R1]
    linear_combination (-‖p‖ ^ 2) * (Real.sin_sq_add_cos_sq β)
  have ab : ang N ≤ β := by
    refine Real.arcsin_le_arcsin ?_
    apply Real.sqrt_le_iff.2 ⟨q0.le, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : ((N : ℝ) + 1) / (2 * N) = (1 + 1 / N) / 2 := by field_simp
    rw [this]
    exact pR
  have a0 : 0 ≤ ang N := Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)
  have cmp : low N ≤ Real.cos β + β * Real.sin β := grow ⟨a0, ab.trans β1⟩ ⟨β0, β1⟩ ab
  have nq : ‖o - p - (o + p)‖ = 2 * ‖p‖ := by
    have : o - p - (o + p) = -((2 : ℝ) • p) := by rw [two_smul]; abel
    rw [this, norm_neg, norm_smul]
    norm_num
  rw [nq, root]
  have := mul_le_mul_of_nonneg_right cmp (by positivity : 0 ≤ 2 * ‖p‖)
  nlinarith

/-- In every dimension the lower limit is above `1.262`. -/
theorem low_all {N : ℕ} (hN : 1 ≤ N) : 1.262 < low N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have a1 : Real.pi / 4 ≤ ang N := by
    rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      Real.sin_pi_div_four]
    refine Real.arcsin_le_arcsin ?_
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (by positivity)]
    linarith
  have h := grow ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨Real.arcsin_nonneg.2 (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩ a1
  simp only [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  refine lt_of_lt_of_le ?_ h
  have r2 : 1.41421 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have := Real.pi_gt_d4
  nlinarith

/-- For surfaces in ordinary space the lower limit is above `1.356`. -/
theorem low_three : 1.356 < low 3 := by
  have s2 : √(((3 : ℕ) + 1 : ℝ) / (2 * (3 : ℕ))) = √(2 / 3) := by norm_num
  have s0 : 0 ≤ √(2 / 3 : ℝ) := Real.sqrt_nonneg _
  have s1 : √(2 / 3 : ℝ) ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have sα : Real.sin (ang 3) = √(2 / 3) := by
    rw [ang, s2, Real.sin_arcsin (by linarith) s1]
  have αle : ang 3 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have α0 : 0 ≤ ang 3 := Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)
  have cα : Real.cos (ang 3) = √(1 / 3) := by
    have h0 : 0 ≤ Real.cos (ang 3) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) αle
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) h0]
    have h1 := Real.sin_sq_add_cos_sq (ang 3)
    rw [sα, Real.sq_sqrt (by norm_num)] at h1
    linarith
  have αge : 0.954 ≤ ang 3 := by
    have p1 := Real.pi_gt_d4
    have p2 := Real.pi_lt_d4
    rw [ang, s2]
    refine (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).2 ?_
    apply Real.le_sqrt_of_sq_le
    have h1 := Real.cos_sq (0.954 : ℝ)
    have h2 := Real.sin_sq_add_cos_sq (0.954 : ℝ)
    have h3 : Real.cos (2 * 0.954) = -Real.sin (2 * 0.954 - Real.pi / 2) := by
      rw [Real.sin_sub_pi_div_two, neg_neg]
    have x0 : 0 ≤ 2 * 0.954 - Real.pi / 2 := by linarith
    have x1 : 2 * 0.954 - Real.pi / 2 ≤ 0.33725 := by linarith
    have h4 : Real.sin (2 * 0.954 - Real.pi / 2) ≤ Real.sin 0.33725 :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) x1
    have h5 := (abs_le.1 (Real.sin_bound (x := 0.33725) (by norm_num [abs_of_pos]))).2
    have h6 : Real.sin 0.33725 ≤ 1 / 3 := by
      rw [abs_of_pos (by norm_num)] at h5
      norm_num at h5 ⊢
      linarith
    linarith
  have r1 : 0.57735 < √(1 / 3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have r2 : 0.81649 < √(2 / 3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [low, sα, cα]
  nlinarith

end Roundness
