import Roundness.Solid
import Roundness.Recipe

/-!
# The main step: a path through an unused direction
-/

open Set MeasureTheory

namespace Roundness

/-- The square-root lift changes no faster than the numbers inside it. -/
theorem lift_lip {a b c : ℝ} (u v u' v' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (√(c + a * u ^ 2 + b * v ^ 2) - √(c + a * u' ^ 2 + b * v' ^ 2)) ^ 2
      ≤ a * (u - u') ^ 2 + b * (v - v') ^ 2 := by
  have h1 : 0 ≤ c + a * u ^ 2 + b * v ^ 2 := by positivity
  have h2 : 0 ≤ c + a * u' ^ 2 + b * v' ^ 2 := by positivity
  have key : c + a * (u * u') + b * (v * v')
      ≤ √(c + a * u ^ 2 + b * v ^ 2) * √(c + a * u' ^ 2 + b * v' ^ 2) := by
    rw [← Real.sqrt_mul h1]
    apply Real.le_sqrt_of_sq_le
    have e : (c + a * u ^ 2 + b * v ^ 2) * (c + a * u' ^ 2 + b * v' ^ 2)
        - (c + a * (u * u') + b * (v * v')) ^ 2
        = c * a * (u - u') ^ 2 + c * b * (v - v') ^ 2 + a * b * (u * v' - u' * v) ^ 2 := by ring
    have : 0 ≤ c * a * (u - u') ^ 2 + c * b * (v - v') ^ 2 + a * b * (u * v' - u' * v) ^ 2 := by
      positivity
    linarith
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]

/-! ### One coordinate

A coordinate of `p` is `P - M` and of `q` is `Q - L`, with positive parts `P, Q` and negative
parts `M, L`. -/

/-- The negative part along the path. -/
noncomputable def ng (P M Q L t : ℝ) : ℝ :=
  if 0 < P then L * rr t else if 0 < Q then M * rr (1 - t) else M * (1 - ps t) + L * ps t

noncomputable def dng (P M Q L t : ℝ) : ℝ :=
  if 0 < P then L * drr t else if 0 < Q then M * -drr (1 - t) else (L - M) * dps t

/-- The coordinate along the path. -/
noncomputable def zz (d P M Q L t : ℝ) : ℝ := P * ff d t + Q * gg d t - ng P M Q L t
noncomputable def dzz (d P M Q L t : ℝ) : ℝ := P * dff d t + Q * dgg d t - dng P M Q L t

theorem hasDerivAt_rflip (t : ℝ) : HasDerivAt (fun s => rr (1 - s)) (-drr (1 - t)) t := by
  refine ((hasDerivAt_rr (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
  ring

theorem clock_zz (d P M Q L : ℝ) : Clock (zz d P M Q L) (dzz d P M Q L) := by
  refine Clock.of_cont (fun t => ?_) ?_
  · refine (((hasDerivAt_ff d t).const_mul P).add ((hasDerivAt_gg d t).const_mul Q)).sub ?_
    unfold ng dng
    split_ifs
    · exact (hasDerivAt_rr t).const_mul L
    · exact (hasDerivAt_rflip t).const_mul M
    · refine ((((hasDerivAt_ps t).const_sub 1).const_mul M).add
        ((hasDerivAt_ps t).const_mul L)).congr_deriv ?_
      ring
  · have h1 := continuous_dff d
    have h2 := continuous_dgg d
    have h3 := continuous_drr
    have h4 := continuous_dps
    unfold dzz dng
    split_ifs <;> fun_prop

theorem Clock.flip {h h' : ℝ → ℝ} (H : Clock h h') :
    Clock (fun t => h (1 - t)) (fun t => -h' (1 - t)) where
  int s t := by
    have h : IntervalIntegrable (fun x => h' (1 - x)) volume s t := by
      simpa using (H.int (1 - s) (1 - t)).comp_sub_left 1
    exact h.neg
  sq s t := by
    have := (H.sq (1 - s) (1 - t)).comp_sub_left 1
    simpa using this
  ftc s t := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (fun x => h' x),
      H.ftc]
    ring

/-- Integrals of the products that occur. -/
noncomputable def FF (d : ℝ) : ℝ :=
  4 / 3 + 46 / 315 * d ^ 2 + 32 / 315 * d ^ 3 + 1649 / 41580 * d ^ 4
noncomputable def FG (d : ℝ) : ℝ :=
  -(4 / 3) + 2 / 315 * d ^ 2 + 32 / 315 * d ^ 3 + 389 / 13860 * d ^ 4
noncomputable def FR (d : ℝ) : ℝ := 218 / 245 + 37729 / 183750 * d + 1237382 / 9646875 * d ^ 2

theorem int_comb {u1 u2 u3 u4 u5 : ℝ → ℝ} (h1 : Continuous u1) (h2 : Continuous u2)
    (h3 : Continuous u3) (h4 : Continuous u4) (h5 : Continuous u5) (c1 c2 c3 c4 c5 : ℝ) :
    ∫ t in (0 : ℝ)..1, (c1 * u1 t + c2 * u2 t + c3 * u3 t + c4 * u4 t + c5 * u5 t)
      = c1 * (∫ t in (0 : ℝ)..1, u1 t) + c2 * (∫ t in (0 : ℝ)..1, u2 t)
        + c3 * (∫ t in (0 : ℝ)..1, u3 t) + c4 * (∫ t in (0 : ℝ)..1, u4 t)
        + c5 * (∫ t in (0 : ℝ)..1, u5 t) := by
  have i : ∀ u : ℝ → ℝ, Continuous u → ∀ c : ℝ,
      IntervalIntegrable (fun t => c * u t) volume 0 1 := fun u h c =>
    (continuous_const.mul h).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((((i u1 h1 c1).add (i u2 h2 c2)).add (i u3 h3 c3)).add
      (i u4 h4 c4)) (i u5 h5 c5),
    intervalIntegral.integral_add (((i u1 h1 c1).add (i u2 h2 c2)).add (i u3 h3 c3)) (i u4 h4 c4),
    intervalIntegral.integral_add ((i u1 h1 c1).add (i u2 h2 c2)) (i u3 h3 c3),
    intervalIntegral.integral_add (i u1 h1 c1) (i u2 h2 c2)]
  simp only [intervalIntegral.integral_const_mul]

theorem int_zz (d : ℝ) {P M Q L : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPM : P * M = 0)
    (hQL : Q * L = 0) :
    ∫ t in (0 : ℝ)..1, dzz d P M Q L t ^ 2 ≤ FF d * (P ^ 2 + Q ^ 2) + 2 * FG d * (P * Q)
      + 39 / 20 * (M - L) ^ 2 + 2 * (P * L + Q * M) * FR d := by
  have c1 := continuous_dff d
  have c2 := continuous_dgg d
  have c3 := continuous_drr
  have c4 := continuous_dps
  have iF := int_ff d
  have iG := int_gg d
  have iC := int_fg d
  by_cases h : 0 < P
  · have hM : M = 0 := (mul_eq_zero.1 hPM).resolve_left h.ne'
    have e : ∀ t, dzz d P M Q L t ^ 2 = P ^ 2 * dff d t ^ 2 + Q ^ 2 * dgg d t ^ 2
        + 2 * (P * Q) * (dff d t * dgg d t) + L ^ 2 * drr t ^ 2
        + -(2 * (P * L)) * (dff d t * drr t) := by
      intro t
      rw [dzz, dng, if_pos h]
      linear_combination (-2 * dgg d t * drr t) * hQL
    simp only [e]
    rw [int_comb (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop), iF, iG, iC,
      int_rr, int_fr, hM, FF, FG, FR]
    nlinarith [sq_nonneg L]
  · have hP0 : P = 0 := le_antisymm (not_lt.1 h) hP
    by_cases h' : 0 < Q
    · have hL : L = 0 := (mul_eq_zero.1 hQL).resolve_left h'.ne'
      have e : ∀ t, dzz d P M Q L t ^ 2 = P ^ 2 * dff d t ^ 2 + Q ^ 2 * dgg d t ^ 2
          + 2 * (P * Q) * (dff d t * dgg d t) + M ^ 2 * drr (1 - t) ^ 2
          + -(2 * (Q * M)) * (dgg d t * -drr (1 - t)) := by
        intro t
        rw [dzz, dng, if_neg h, if_pos h', hP0]
        ring
      have iR : ∫ t in (0 : ℝ)..1, drr (1 - t) ^ 2 = 40 / 21 := by
        rw [← int_rr]
        exact flip_int fun t => drr t ^ 2
      simp only [e]
      rw [int_comb (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop), iF, iG, iC,
        iR, int_gr, hL, hP0, FF, FG, FR]
      nlinarith [sq_nonneg M]
    · have hQ0 : Q = 0 := le_antisymm (not_lt.1 h') hQ
      have e : ∀ t, dzz d P M Q L t ^ 2 = (M - L) ^ 2 * dps t ^ 2 := by
        intro t
        rw [dzz, dng, if_neg h, if_neg h', hP0, hQ0]
        ring
      simp only [e, intervalIntegral.integral_const_mul]
      rw [int_pp, hP0, hQ0]
      nlinarith [sq_nonneg (M - L)]

section
variable {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1)
include e0 e1

/-- What one coordinate contributes to `G` along the path. -/
theorem gam_zz {d t P M Q L : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hPM : P * M = 0) (hQL : Q * L = 0) :
    (P * ff d t + Q * gg d t) ^ 2 + e * ((1 - ps t) * M ^ 2 + ps t * L ^ 2 - (M - L) ^ 2)
      - 2 * (P * L) * kk t ^ 2 - 2 * (Q * M) * kk (1 - t) ^ 2 ≤ gam e (zz d P M Q L t) := by
  have hp := ph_mem t0 t1
  have f0 : 0 ≤ ff d t := (sub_nonneg.2 hp.2).trans (bf_low d0 d1 hp.1 hp.2)
  have g0 : 0 ≤ gg d t := by
    have := bf_low d0 d1 (sub_nonneg.2 hp.2) (by linarith [hp.1] : 1 - ph t ≤ 1)
    rw [gg]
    linarith [hp.1]
  have s0 : 0 ≤ ps t := by rw [ps]; nlinarith [hp.1, hp.2]
  have s1 : ps t ≤ 1 := by rw [ps]; nlinarith [sq_nonneg (1 - ph t)]
  have r0 : ∀ s, 0 ≤ rr s := fun s => sq_nonneg _
  have k1 := lift_enough d0 d1 t1
  have k2 : gg d t * rr (1 - t) ≤ kk (1 - t) ^ 2 := by
    rw [gg_eq]
    exact lift_enough d0 d1 (by linarith)
  have n0 : 0 ≤ ng P M Q L t := by
    unfold ng
    split_ifs
    · exact mul_nonneg hL (r0 _)
    · exact mul_nonneg hM (r0 _)
    · exact add_nonneg (mul_nonneg hM (by linarith)) (mul_nonneg hL s0)
  have a0 : 0 ≤ P * ff d t + Q * gg d t := add_nonneg (mul_nonneg hP f0) (mul_nonneg hQ g0)
  have main := gam_sub e0 e1 a0 n0
  have c1 : (P * ff d t + Q * gg d t) * ng P M Q L t
      ≤ P * L * kk t ^ 2 + Q * M * kk (1 - t) ^ 2 := by
    have q1 := mul_nonneg (mul_nonneg hP hL) (sq_nonneg (kk t))
    have q2 := mul_nonneg (mul_nonneg hQ hM) (sq_nonneg (kk (1 - t)))
    unfold ng
    split_ifs with h h'
    · have := mul_le_mul_of_nonneg_left k1 (mul_nonneg hP hL)
      have z : (P * ff d t + Q * gg d t) * (L * rr t) = P * L * (ff d t * rr t) := by
        linear_combination (gg d t * rr t) * hQL
      linarith
    · have := mul_le_mul_of_nonneg_left k2 (mul_nonneg hQ hM)
      have hP0 : P = 0 := le_antisymm (not_lt.1 h) hP
      have z : (P * ff d t + Q * gg d t) * (M * rr (1 - t)) = Q * M * (gg d t * rr (1 - t)) := by
        rw [hP0]; ring
      linarith
    · have hP0 : P = 0 := le_antisymm (not_lt.1 h) hP
      have hQ0 : Q = 0 := le_antisymm (not_lt.1 h') hQ
      simp [hP0, hQ0]
  have c2 : (1 - ps t) * M ^ 2 + ps t * L ^ 2 - (M - L) ^ 2 ≤ ng P M Q L t ^ 2 := by
    unfold ng
    split_ifs with h h'
    · have hM0 : M = 0 := (mul_eq_zero.1 hPM).resolve_left h.ne'
      rw [hM0]
      nlinarith [sq_nonneg (L * rr t), mul_nonneg (sub_nonneg.2 s1) (sq_nonneg L)]
    · have hL0 : L = 0 := (mul_eq_zero.1 hQL).resolve_left h'.ne'
      rw [hL0]
      nlinarith [sq_nonneg (M * rr (1 - t)), mul_nonneg s0 (sq_nonneg M)]
    · have : 0 ≤ (1 - ps t * (1 - ps t)) * (M - L) ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      nlinarith
  have c3 := mul_le_mul_of_nonneg_left c2 e0.le
  rw [zz]
  linarith

end

/-- The balance inequality (1) for the lengths `a ≥ b` of the positive parts. -/
theorem balance {d t a b : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hb : 0 ≤ b)
    (hab : b ≤ a) : (1 - ps t) * a ^ 2 + ps t * b ^ 2
      ≤ ff d t ^ 2 * a ^ 2 + gg d t ^ 2 * b ^ 2 + 2 * (ff d t * gg d t) * ((1 - d) * (a * b)) := by
  have hp := ph_mem t0 t1
  have h1 := bf_low d0 d1 hp.1 hp.2
  have h2 := bf_low d0 d1 (sub_nonneg.2 hp.2) (by linarith [hp.1] : 1 - ph t ≤ 1)
  have h3 := bf_balance d0 d1 hp.1 hp.2
  have es : 1 - ps t = (1 - ph t) ^ 2 := by rw [ps]; ring
  have es' : ps t = 1 - (1 - ph t) ^ 2 := rfl
  rw [es, es', ff, gg]
  have f0 : 0 ≤ bf d (ph t) := by linarith [hp.2]
  have g0 : 0 ≤ bf d (1 - ph t) := by linarith [hp.1]
  have A0 : 0 ≤ bf d (ph t) ^ 2 - (1 - ph t) ^ 2 := by
    nlinarith [hp.2]
  have A1 : 0 ≤ 2 * (1 - d) * (bf d (ph t) * bf d (1 - ph t)) :=
    mul_nonneg (by linarith) (mul_nonneg f0 g0)
  have q1 := mul_nonneg A0 (sub_nonneg.2 (pow_le_pow_left₀ hb hab 2))
  have q2 := mul_nonneg A1 (mul_nonneg hb (sub_nonneg.2 hab))
  have q3 := mul_nonneg (sub_nonneg.2 h3) (sq_nonneg b)
  linarith

/-- The energy inequality (2) for the lengths `a, b` of the positive parts. -/
theorem energy_pos {d a b : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FF d * (a ^ 2 + b ^ 2) + 2 * FG d * ((1 - d) * (a * b))
      ≤ 39 / 20 * (a ^ 2 + b ^ 2 - 2 * ((1 - d) * (a * b))) := by
  have d2 : d ^ 2 ≤ 1 := pow_le_one₀ d0 d1
  have d3 : d ^ 3 ≤ 1 := pow_le_one₀ d0 d1
  have d4 : d ^ 4 ≤ 1 := pow_le_one₀ d0 d1
  have p2 : 0 ≤ d ^ 2 := by positivity
  have p3 : 0 ≤ d ^ 3 := by positivity
  have p4 : 0 ≤ d ^ 4 := by positivity
  have h1 : FF d ≤ 39 / 20 := by rw [FF]; linarith
  have h2 : FF d + (1 - d) * FG d ≤ 39 / 20 * d := by
    have e : FF d + (1 - d) * FG d = d * (4 / 3 + 16 / 105 * d + 62 / 315 * d ^ 2
        - 32 / 945 * d ^ 3 - 389 / 13860 * d ^ 4) := by rw [FF, FG]; ring
    rw [e, mul_comm (39 / 20) d]
    refine mul_le_mul_of_nonneg_left ?_ d0
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (a - b)),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hb)]

theorem FR_le {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) : FR d + 39148781 / 54000000 ≤ 39 / 20 := by
  have d2 : d ^ 2 ≤ 1 := pow_le_one₀ d0 d1
  rw [FR]
  linarith

theorem ng_zero {P M Q L : ℝ} (hPM : P * M = 0) : ng P M Q L 0 = M := by
  unfold ng
  split_ifs with h
  · rw [rr_zero, mul_zero, (mul_eq_zero.1 hPM).resolve_left h.ne']
  · rw [sub_zero, rr_one, mul_one]
  · rw [ps_zero]; ring

theorem ng_one {P M Q L : ℝ} (hQL : Q * L = 0) : ng P M Q L 1 = L := by
  unfold ng
  split_ifs with h h'
  · rw [rr_one, mul_one]
  · rw [sub_self, rr_zero, mul_zero, (mul_eq_zero.1 hQL).resolve_left h'.ne']
  · rw [ps_one]; ring

end Roundness
