import Roundness.Step

/-!
# Closed convex spheres whose worst arc / chord is below 1.4, which is below √2

`main_theorem`: for every `N ≥ 2·10²⁰` the surface `|x₊|² + 10⁻⁶ |x₋|² = 1` in `ℝᴺ` is the boundary
of a compact convex body, is homeomorphic to the unit sphere, and any two of its points `p, q` are
joined by a curve on it of length at most `1.4 |p - q|`.
-/

open Set MeasureTheory

namespace Roundness

variable {N : ℕ}

/-- Positive and negative part of a coordinate. -/
noncomputable def po (s : ℝ) : ℝ := max s 0
noncomputable def ne (s : ℝ) : ℝ := max (-s) 0

theorem po_nonneg (s : ℝ) : 0 ≤ po s := le_max_right _ _
theorem ne_nonneg (s : ℝ) : 0 ≤ ne s := le_max_right _ _
theorem po_mul_ne (s : ℝ) : po s * ne s = 0 := by
  rcases le_total 0 s with h | h
  · simp [ne, h]
  · simp [po, h]
theorem po_sub_ne (s : ℝ) : po s - ne s = s := by
  rcases le_total 0 s with h | h
  · simp [po, ne, h]
  · simp [po, ne, h]

theorem gam_split (e s : ℝ) : gam e s = po s ^ 2 + e * ne s ^ 2 := rfl

section
variable {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1)
include e0 e1

/-- The main step when the positive part of `p` is at least as long as that of `q`. -/
theorem step_aux (j : Fin N) {p q : V N} (hp : G e p = 1) (hq : G e q = 1) (pj : p j = 0)
    (qj : q j = 0) (hab : ∑ i, po (q i) ^ 2 ≤ ∑ i, po (p i) ^ 2) (hne : p ≠ q) :
    Within {x | 1 ≤ G e x} p q ((√(39 / 20) + 2 * √e) * ‖q - p‖) := by
  classical
  set l := ‖q - p‖ with hl
  have l0 : 0 < l := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  set S := ∑ i, po (p i) * po (q i) with hS
  set a := √(∑ i, po (p i) ^ 2) with ha
  set b := √(∑ i, po (q i) ^ 2) with hb
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have ba : b ≤ a := Real.sqrt_le_sqrt hab
  have a2 : a ^ 2 = ∑ i, po (p i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have b2 : b ^ 2 = ∑ i, po (q i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (po_nonneg _) (po_nonneg _)
  have Sab : S ≤ a * b := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  obtain ⟨d, d0, d1, hd⟩ : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (1 - d) * (a * b) = S := by
    rcases eq_or_lt_of_le (mul_nonneg a0 b0) with h | h
    · exact ⟨1, zero_le_one, le_rfl, by rw [← h] at Sab ⊢; linarith⟩
    · refine ⟨1 - S / (a * b), ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one h]; exact Sab
      · linarith [div_nonneg S0 h.le]
      · rw [sub_sub_cancel, div_mul_cancel₀ _ h.ne']
  -- the sizes that go with the two kinds of sign change
  set A := ∑ i, po (p i) * ne (q i) with hA
  set B := ∑ i, po (q i) * ne (p i) with hB
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => mul_nonneg (po_nonneg _) (ne_nonneg _)
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => mul_nonneg (po_nonneg _) (ne_nonneg _)
  set D := ∑ i, (ne (p i) - ne (q i)) ^ 2 with hD
  have hl2 : l ^ 2 = a ^ 2 + b ^ 2 - 2 * S + D + 2 * (A + B) := by
    rw [hl, EuclideanSpace.real_norm_sq_eq, a2, b2, hS, hD, hA, hB]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := po_sub_ne (p i)
    have h2 := po_sub_ne (q i)
    have h3 := po_mul_ne (p i)
    have h4 := po_mul_ne (q i)
    have h5 : q i - p i = po (q i) - ne (q i) - (po (p i) - ne (p i)) := by rw [h1, h2]
    rw [h5]
    linear_combination -2 * h3 - 2 * h4
  have Dl : D ≤ l ^ 2 := by
    have : 0 ≤ a ^ 2 + b ^ 2 - 2 * S := by nlinarith [sq_nonneg (a - b)]
    linarith
  -- the path
  set z : Fin N → ℝ → ℝ := fun i => zz d (po (p i)) (ne (p i)) (po (q i)) (ne (q i)) with hz
  set z' : Fin N → ℝ → ℝ := fun i => dzz d (po (p i)) (ne (p i)) (po (q i)) (ne (q i)) with hz'
  have cz : ∀ i, Clock (z i) (z' i) := fun i => clock_zz _ _ _ _ _
  set w : ℝ → ℝ := fun t => √(e * l ^ 2 + 2 * A * kk t ^ 2 + 2 * B * kk (1 - t) ^ 2) with hw
  have w0 : ∀ t, 0 ≤ w t := fun t => Real.sqrt_nonneg _
  have w2 : ∀ t, w t ^ 2 = e * l ^ 2 + 2 * A * kk t ^ 2 + 2 * B * kk (1 - t) ^ 2 := fun t =>
    Real.sq_sqrt (by positivity)
  have zj : ∀ t, z j t = 0 := by
    intro t
    simp [hz, zz, ng, pj, qj, po, ne]
  set y : ℝ → V N := fun t => WithLp.toLp 2 fun i => if i = j then w t else z i t with hy
  have yi : ∀ t i, y t i = if i = j then w t else z i t := fun t i => rfl
  have cont_z : ∀ i, Continuous (z i) := by
    intro i
    have h1 : Continuous (ff d) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_ff d t).continuousAt
    have h2 : Continuous (gg d) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_gg d t).continuousAt
    have h3 : Continuous rr := continuous_iff_continuousAt.2 fun t => (hasDerivAt_rr t).continuousAt
    have h4 : Continuous ps := continuous_iff_continuousAt.2 fun t => (hasDerivAt_ps t).continuousAt
    simp only [hz]
    unfold zz ng
    split_ifs <;> fun_prop
  have cont_w : Continuous w := by
    have := continuous_kk
    simp only [hw]
    fun_prop
  have cont_y : Continuous y := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : i = j
    · simpa [h] using cont_w
    · simpa [h] using cont_z i
  have w_zero : w 0 = √e * l := by
    simp only [hw, kk_zero, sub_zero, kk_one]
    rw [← Real.sqrt_sq l0.le, ← Real.sqrt_mul e0.le, Real.sqrt_sq l0.le]
    norm_num
  have w_one : w 1 = √e * l := by
    simp only [hw, kk_zero, sub_self, kk_one]
    rw [← Real.sqrt_sq l0.le, ← Real.sqrt_mul e0.le, Real.sqrt_sq l0.le]
    norm_num
  have y_zero : y 0 = p + EuclideanSpace.single j (√e * l) := by
    ext i
    rw [yi, PiLp.add_apply, PiLp.single_apply]
    split_ifs with h
    · rw [h, pj, zero_add, w_zero]
    · simp only [hz, zz, ff_zero, gg_zero, ng_zero (po_mul_ne (p i))]
      linarith [po_sub_ne (p i)]
  have y_one : y 1 = q + EuclideanSpace.single j (√e * l) := by
    ext i
    rw [yi, PiLp.add_apply, PiLp.single_apply]
    split_ifs with h
    · rw [h, qj, zero_add, w_one]
    · simp only [hz, zz, ff_one, gg_one, ng_one (po_mul_ne (q i))]
      linarith [po_sub_ne (q i)]
  -- the path stays outside the solid
  have out : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ G e (y t) := by
    intro t ht
    have h1 : G e (y t) = (∑ i, gam e (z i t)) + w t ^ 2 := by
      have e2 : ∀ i, gam e (y t i) = gam e (z i t) + if i = j then w t ^ 2 else 0 := by
        intro i
        rw [yi]
        split_ifs with h
        · rw [h, zj, gam_pos (w0 t), gam_pos le_rfl]; ring
        · rw [add_zero]
      simp only [G, e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      gam_zz e0 e1 d0 d1 ht.1 ht.2 (po_nonneg (p i)) (ne_nonneg (p i)) (po_nonneg (q i))
        (ne_nonneg (q i)) (po_mul_ne (p i)) (po_mul_ne (q i))
    have h3 := balance d0 d1 ht.1 ht.2 b0 ba
    rw [hd] at h3
    have h4 : ∑ i, ((po (p i) * ff d t + po (q i) * gg d t) ^ 2
        + e * ((1 - ps t) * ne (p i) ^ 2 + ps t * ne (q i) ^ 2 - (ne (p i) - ne (q i)) ^ 2)
        - 2 * (po (p i) * ne (q i)) * kk t ^ 2 - 2 * (po (q i) * ne (p i)) * kk (1 - t) ^ 2)
        = ff d t ^ 2 * a ^ 2 + gg d t ^ 2 * b ^ 2 + 2 * (ff d t * gg d t) * S
          + e * ((1 - ps t) * (∑ i, ne (p i) ^ 2) + ps t * (∑ i, ne (q i) ^ 2) - D)
          - 2 * A * kk t ^ 2 - 2 * B * kk (1 - t) ^ 2 := by
      rw [a2, b2, hS, hD, hA, hB]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h4] at h2
    have gp : a ^ 2 + e * (∑ i, ne (p i) ^ 2) = 1 := by
      rw [a2, Finset.mul_sum, ← Finset.sum_add_distrib, ← hp]; rfl
    have gq : b ^ 2 + e * (∑ i, ne (q i) ^ 2) = 1 := by
      rw [b2, Finset.mul_sum, ← Finset.sum_add_distrib, ← hq]; rfl
    have h5 := mul_le_mul_of_nonneg_left Dl e0.le
    have h6 : (1 - ps t) * a ^ 2 + ps t * b ^ 2
        + e * ((1 - ps t) * (∑ i, ne (p i) ^ 2) + ps t * (∑ i, ne (q i) ^ 2)) = 1 := by
      linear_combination (1 - ps t) * gp + ps t * gq
    rw [h1, w2]
    have h7 : ∑ i, gam e (z i t) = ∑ i, gam e (zz d (po (p i)) (ne (p i)) (po (q i)) (ne (q i)) t) :=
      rfl
    rw [h7]
    linarith
  -- the energy of the path
  have ck := clock_kk
  have ck' := clock_kk.flip
  set E : ℝ → ℝ := fun t => (∑ i, ∫ x in (0 : ℝ)..t, z' i x ^ 2)
    + 2 * A * (∫ x in (0 : ℝ)..t, dkk x ^ 2) + 2 * B * (∫ x in (0 : ℝ)..t, (-dkk (1 - x)) ^ 2) with hE
  have dE : ∀ s t, E t - E s = (∑ i, ∫ x in s..t, z' i x ^ 2)
      + 2 * A * (∫ x in s..t, dkk x ^ 2) + 2 * B * (∫ x in s..t, (-dkk (1 - x)) ^ 2) := by
    intro s t
    simp only [hE]
    rw [← intervalIntegral.integral_interval_sub_left (ck.sq 0 t) (ck.sq 0 s),
      ← intervalIntegral.integral_interval_sub_left (ck'.sq 0 t) (ck'.sq 0 s)]
    have : ∀ i, ∫ x in s..t, z' i x ^ 2
        = (∫ x in (0 : ℝ)..t, z' i x ^ 2) - ∫ x in (0 : ℝ)..s, z' i x ^ 2 := fun i =>
      (intervalIntegral.integral_interval_sub_left ((cz i).sq 0 t) ((cz i).sq 0 s)).symm
    simp only [this, Finset.sum_sub_distrib]
    ring
  have inc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ‖y t - y s‖ ^ 2 ≤ (t - s) * (E t - E s) := by
    intro s t _ hst _
    have h1 : ‖y t - y s‖ ^ 2 ≤ (∑ i, (z i t - z i s) ^ 2) + (w t - w s) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have e2 : ∀ i, (y t - y s) i ^ 2 = (z i t - z i s) ^ 2 + if i = j then (w t - w s) ^ 2 else 0 := by
        intro i
        rw [PiLp.sub_apply, yi, yi]
        split_ifs with h
        · rw [h, zj, zj]; ring
        · rw [add_zero]
      simp only [e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact le_rfl
    have h2 : (w t - w s) ^ 2 ≤ 2 * A * (kk t - kk s) ^ 2 + 2 * B * (kk (1 - t) - kk (1 - s)) ^ 2 :=
      lift_lip _ _ _ _ (by positivity) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (ck.energy hst) (by positivity : 0 ≤ 2 * A)
    have h4 := mul_le_mul_of_nonneg_left (ck'.energy hst) (by positivity : 0 ≤ 2 * B)
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (cz i).energy hst
    rw [← Finset.mul_sum] at h5
    rw [dE]
    linarith
  have tot : E 1 - E 0 ≤ (√(39 / 20) * l) ^ 2 := by
    rw [dE, mul_pow, Real.sq_sqrt (by norm_num), int_kk]
    have k2 : ∫ x in (0 : ℝ)..1, (-dkk (1 - x)) ^ 2 = 39148781 / 54000000 := by
      rw [← int_kk]
      simp only [neg_sq]
      exact flip_int fun t => dkk t ^ 2
    rw [k2]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      int_zz d (po_nonneg (p i)) (po_nonneg (q i)) (po_mul_ne (p i)) (po_mul_ne (q i))
    have h2 : ∑ i, (FF d * (po (p i) ^ 2 + po (q i) ^ 2) + 2 * FG d * (po (p i) * po (q i))
        + 39 / 20 * (ne (p i) - ne (q i)) ^ 2
        + 2 * (po (p i) * ne (q i) + po (q i) * ne (p i)) * FR d)
        = FF d * (a ^ 2 + b ^ 2) + 2 * FG d * S + 39 / 20 * D + 2 * (A + B) * FR d := by
      rw [a2, b2, hS, hD, hA, hB]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [h2] at h1
    have h3 := energy_pos d0 d1 a0 b0
    rw [hd] at h3
    have h4 := mul_le_mul_of_nonneg_left (FR_le d0 d1) (by positivity : 0 ≤ 2 * (A + B))
    have h5 : ∑ i, ∫ x in (0 : ℝ)..1, z' i x ^ 2
        = ∑ i, ∫ x in (0 : ℝ)..1, dzz d (po (p i)) (ne (p i)) (po (q i)) (ne (q i)) x ^ 2 := rfl
    rw [h5, hl2]
    linarith
  have mid : Within {x | 1 ≤ G e x} (y 0) (y 1) (√(39 / 20) * l) :=
    ⟨y, cont_y.continuousOn, rfl, rfl, out, variation_le_of_energy (by positivity) inc tot⟩
  -- going up and coming down in the unused direction
  have up : ∀ x : V N, G e x = 1 → x j = 0 →
      Within {x | 1 ≤ G e x} x (x + EuclideanSpace.single j (√e * l)) (√e * l) := by
    intro x hx xj
    have h1 : ‖x + EuclideanSpace.single j (√e * l) - x‖ = √e * l := by
      rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have seg : Within {x | 1 ≤ G e x} x (x + EuclideanSpace.single j (√e * l))
        ‖x + EuclideanSpace.single j (√e * l) - x‖ := by
      apply within_segment
      intro t ht
      rw [add_sub_cancel_left]
      change 1 ≤ G e _
      rw [← hx]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
      split_ifs with h
      · rw [h, xj, gam_pos le_rfl]
        have := gam_nonneg e0 e1 (0 + t • (√e * l))
        simpa using this
      · simp
    rwa [h1] at seg
  have h1 := up p hp pj
  have h2 := (up q hq qj).symm
  rw [← y_zero] at h1
  rw [← y_one] at h2
  exact ((h1.trans mid (by positivity) (by positivity)).trans h2 (by positivity)
    (by positivity)).mono (le_of_eq (by ring))

/-- **Main step.** If some coordinate is unused by both points, a short curve joins them. -/
theorem main_step (j : Fin N) {p q : V N} (hp : G e p = 1) (hq : G e q = 1) (pj : p j = 0)
    (qj : q j = 0) :
    Within {x | G e x = 1} p q ((√(39 / 20) + 2 * √e) * ‖q - p‖) := by
  refine push e0 e1 ?_ hp hq
  by_cases hne : p = q
  · subst hne
    have h : Within {x | 1 ≤ G e x} p p ‖p - p‖ := within_segment fun t _ => by simp [hp]
    simpa using h
  · rcases le_total (∑ i, po (q i) ^ 2) (∑ i, po (p i) ^ 2) with h | h
    · exact step_aux e0 e1 j hp hq pj qj h hne
    · have := (step_aux e0 e1 j hq hp qj pj h (Ne.symm hne)).symm
      rwa [norm_sub_rev] at this

/-- Remove a small coordinate and return to the surface. -/
theorem remove (j : Fin N) {p : V N} {s : ℝ} (hp : G e p = 1) (s0 : 0 ≤ s) (s1 : s ^ 2 ≤ 1 / 2)
    (hs : p j ^ 2 ≤ s ^ 2) : ∃ p' : V N, G e p' = 1 ∧ p' j = 0 ∧ ‖p' - p‖ ≤ s + s ^ 2 / √e := by
  have es : 0 < √e := Real.sqrt_pos.2 e0
  set r := p - EuclideanSpace.single j (p j) with hr
  have rj : r j = 0 := by simp [hr]
  have Gr : G e r = 1 - gam e (p j) := by
    rw [← hp, G, G, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (a := j) _ (fun i => gam e (p i)) (Finset.mem_univ j), rj,
      gam_pos le_rfl]
    have : ∀ i ∈ Finset.univ.erase j, gam e (r i) = gam e (p i) := by
      intro i hi
      have : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hr, this]
    rw [Finset.sum_congr rfl this]
    ring
  have g1 : gam e (p j) ≤ s ^ 2 := (gam_le e0 e1 _).trans hs
  have g0 := gam_nonneg e0 e1 (p j)
  have Gpos : 0 < G e r := by rw [Gr]; linarith
  have G1 : G e r ≤ 1 := by rw [Gr]; linarith
  set c := (√(G e r))⁻¹ with hc
  have sq0 : 0 < √(G e r) := Real.sqrt_pos.2 Gpos
  have c0 : 0 < c := inv_pos.2 sq0
  have c2 : c ^ 2 * G e r = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt Gpos.le, inv_mul_cancel₀ Gpos.ne']
  have c1 : 1 ≤ c := by
    by_contra h
    push Not at h
    have : c ^ 2 < 1 := by nlinarith
    nlinarith
  have cs : c ≤ 1 + s ^ 2 := by
    by_contra h
    push Not at h
    have h1 : (1 + s ^ 2) ^ 2 < c ^ 2 := by nlinarith [sq_nonneg s]
    have h2 : 1 - s ^ 2 ≤ G e r := by rw [Gr]; linarith
    have h3 : (1 + s ^ 2) ^ 2 * (1 - s ^ 2) < 1 := by
      calc (1 + s ^ 2) ^ 2 * (1 - s ^ 2) < c ^ 2 * (1 - s ^ 2) := by
            apply mul_lt_mul_of_pos_right h1; linarith
        _ ≤ c ^ 2 * G e r := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 1 := c2
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 s1), sq_nonneg s,
      mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg s)) (sub_nonneg.2 s1)]
  have nr : ‖r‖ ≤ 1 / √e := by
    rw [le_div_iff₀ es]
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, Real.sq_sqrt e0.le]
    linarith [G_ge e0 e1 r]
  refine ⟨c • r, by rw [G_smul c0.le, c2], by simp [rj], ?_⟩
  have e3 : c • r - p = (c - 1) • r - EuclideanSpace.single j (p j) := by
    rw [hr, sub_smul, one_smul]; abel
  rw [e3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by linarith : 0 ≤ c - 1)]
  have n1 : ‖p j‖ ≤ s := by
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq hs s0
  have n2 : (c - 1) * ‖r‖ ≤ s ^ 2 * (1 / √e) :=
    mul_le_mul (by linarith) nr (norm_nonneg _) (sq_nonneg _)
  rw [mul_one_div] at n2
  linarith

/-- In high dimension two points of the surface always share a coordinate that both hardly use. -/
theorem small_coordinate (hN : 0 < N) {p q : V N} {s : ℝ} (hp : G e p = 1) (hq : G e q = 1)
    (hs : 2 / e ≤ N * s ^ 2) : ∃ j : Fin N, p j ^ 2 ≤ s ^ 2 ∧ q j ^ 2 ≤ s ^ 2 := by
  by_contra h
  push Not at h
  have hc : ∀ j, s ^ 2 < p j ^ 2 + q j ^ 2 := by
    intro j
    by_cases hj : p j ^ 2 ≤ s ^ 2
    · linarith [h j hj, sq_nonneg (p j)]
    · linarith [not_le.1 hj, sq_nonneg (q j)]
  have h1 : ∑ _j : Fin N, s ^ 2 < ∑ j, (p j ^ 2 + q j ^ 2) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j _ => hc j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq] at h1
  have h2 := G_ge e0 e1 p
  have h3 := G_ge e0 e1 q
  rw [hp] at h2
  rw [hq] at h3
  have h4 : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ 2 / e := by
    rw [le_div_iff₀ e0]
    linarith
  linarith

end

/-- The surface `|x₊|² + 10⁻⁶ |x₋|² = 1`. -/
def surface (N : ℕ) : Set (V N) := {x | G (1 / 1000000) x = 1}

/-- Any two points of the surface are joined on it by a curve of length at most `1.4` times
their straight distance. -/
theorem surface_short (hN : 2 * 10 ^ 20 ≤ N) {p q : V N} (hp : p ∈ surface N) (hq : q ∈ surface N) :
    Within (surface N) p q (7 / 5 * ‖q - p‖) := by
  have e0 : (0 : ℝ) < 1 / 1000000 := by norm_num
  have e1 : (1 / 1000000 : ℝ) ≤ 1 := by norm_num
  have es : √(1 / 1000000 : ℝ) = 1 / 1000 := by
    rw [show (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp' : G (1 / 1000000) p = 1 := hp
  have hq' : G (1 / 1000000) q = 1 := hq
  have fact2 : ∀ {x y : V N}, G (1 / 1000000) x = 1 → G (1 / 1000000) y = 1 →
      ‖y - x‖ ≤ 1 / 2000 → Within (surface N) x y (5 / 4 * ‖y - x‖) := by
    intro x y hx hy h
    refine (near e0 e1 hx hy (by rw [es]; linarith)).mono ?_
    have h1 := mul_nonneg (norm_nonneg (y - x)) (sub_nonneg.2 h)
    have h2 : ‖y - x‖ ^ 2 / (2 * (1 / 1000)) = 500 * ‖y - x‖ ^ 2 := by ring
    rw [es, h2]
    nlinarith
  rcases le_total ‖q - p‖ (1 / 2000) with h | h
  · exact (fact2 hp' hq' h).mono (by nlinarith [norm_nonneg (q - p)])
  · have hN' : (2 * 10 ^ 20 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨j, h1, h2⟩ := small_coordinate e0 e1 (by omega) hp' hq'
      (s := 1 / 10 ^ 7) (by nlinarith)
    obtain ⟨p', a1, a2, a3⟩ := remove e0 e1 j hp' (by norm_num) (by norm_num) h1
    obtain ⟨q', b1, b2, b3⟩ := remove e0 e1 j hq' (by norm_num) (by norm_num) h2
    rw [es] at a3 b3
    have a4 : ‖p' - p‖ ≤ 10001 / 10 ^ 11 := a3.trans (by norm_num)
    have b4 : ‖q' - q‖ ≤ 10001 / 10 ^ 11 := b3.trans (by norm_num)
    have m := main_step e0 e1 j a1 b1 a2 b2
    have l1 := fact2 hp' a1 (a4.trans (by norm_num))
    have l3 := (fact2 hq' b1 (b4.trans (by norm_num))).symm
    have tri : ‖q' - p'‖ ≤ ‖q - p‖ + 2 * (10001 / 10 ^ 11) := by
      have : q' - p' = (q - p) + ((q' - q) - (p' - p)) := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (q' - q) (p' - p)
      linarith
    have r1 : √(39 / 20 : ℝ) ≤ 13965 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine ((l1.trans m (by positivity) (by positivity)).trans l3 (by positivity)
      (by positivity)).mono ?_
    rw [es]
    have r2 : (√(39 / 20 : ℝ) + 2 * (1 / 1000)) * ‖q' - p'‖
        ≤ (13965 / 10000 + 2 * (1 / 1000)) * (‖q - p‖ + 2 * (10001 / 10 ^ 11)) :=
      mul_le_mul (by linarith) tri (norm_nonneg _) (by norm_num)
    linarith

theorem bounded_solid (N : ℕ) : Bornology.IsBounded (solid N (1 / 1000000)) := by
  refine (Metric.isBounded_closedBall (x := (0 : V N)) (r := 1000)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h1 := G_ge (e := 1 / 1000000) (by norm_num) (by norm_num) x
  have h2 : G (1 / 1000000) x ≤ 1 := hx
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  linarith

/-- **Theorem.** For every `N ≥ 2·10²⁰` there is a compact convex body in `ℝᴺ` whose boundary `S`
is homeomorphic to the unit sphere, such that any two points `p, q` of `S` are joined by a curve
on `S` of length at most `1.4 |p - q|`. In particular the worst arc / chord is below `√2`. -/
theorem main_theorem (N : ℕ) (hN : 2 * 10 ^ 20 ≤ N) :
    ∃ K : Set (V N), Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      Nonempty (frontier K ≃ₜ Metric.sphere (0 : V N) 1) ∧
      ∀ p ∈ frontier K, ∀ q ∈ frontier K,
        ∃ c : ℝ → V N, ContinuousOn c (Icc 0 1) ∧ c 0 = p ∧ c 1 = q ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier K) ∧
          eVariationOn c (Icc 0 1) ≤ ENNReal.ofReal (1.4 * ‖q - p‖) := by
  have e0 : (0 : ℝ) < 1 / 1000000 := by norm_num
  have e1 : (1 / 1000000 : ℝ) ≤ 1 := by norm_num
  have conv := convex_solid (N := N) e0 e1
  have ne : (interior (solid N (1 / 1000000))).Nonempty := by
    refine ⟨0, interior_maximal (s := solid N (1 / 1000000))
      (t := {x | G (1 / 1000000) x < 1}) (fun y (hy : G _ y < 1) => hy.le)
      (isOpen_lt (continuous_G _) continuous_const) ?_⟩
    change G _ _ < 1
    simp [G, gam]
  refine ⟨solid N (1 / 1000000), conv,
    Metric.isCompact_of_isClosed_isBounded (isClosed_solid _) (bounded_solid N), ne, ?_, ?_⟩
  · obtain ⟨h, -, -, hf⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv ne (bounded_solid N)
    exact ⟨(h.image _).trans (Homeomorph.setCongr hf)⟩
  · intro p hp q hq
    have hf := frontier_solid (N := N) e0 e1
    rw [hf] at hp hq ⊢
    have e : (1.4 : ℝ) = 7 / 5 := by norm_num
    rw [e]
    exact surface_short hN hp hq

/-- The number in the theorem is below `√2`. -/
theorem below_sqrt_two : (1.4 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end Roundness
