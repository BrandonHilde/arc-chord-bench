import CirclePacking.SphereTriangle

/-!
# The total area of the faces

The pyramid with a face as base and the middle of the sphere as apex has volume `det / 6`. The pyramids do not overlap and are
inside the ball, so the sum of their volumes is at most the volume of the ball (`det_sum`).
-/

namespace CirclePacking.Sphere

open Real Finset MeasureTheory Turning

noncomputable section

variable {X : Finset E} {R : ℝ} {x y w : E}

/-- The open corner of the cube, cut off by a plane. -/
def Cor : Set (Fin 3 → ℝ) := {p | (∀ i, 0 < p i) ∧ p 0 + p 1 + p 2 < 1}

lemma cor_vol : ENNReal.ofReal (1 / 6) ≤ volume Cor := by
  classical
  have h := volume_sum_rpow_lt_one (Fin 3) (p := 1) le_rfl
  have g : ((2 * Gamma (1 / 1 + 1)) ^ Fintype.card (Fin 3) / Gamma ((Fintype.card (Fin 3) : ℕ) / 1 + 1) : ℝ) = 8 * (1 / 6) := by
    have g1 : Gamma (1 / 1 + 1) = 1 := by norm_num
    have g2 : Gamma (((Fintype.card (Fin 3) : ℕ) : ℝ) / 1 + 1) = 6 := by
      rw [Fintype.card_fin, div_one, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
    rw [g1, g2, Fintype.card_fin]; norm_num
  rw [g] at h
  let σ : (Fin 3 → Bool) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ε p i => if ε i then p i else -p i
  have mp : ∀ ε, MeasurePreserving (σ ε) := fun ε => by
    refine volume_preserving_pi (f := fun i (t : ℝ) => if ε i then t else -t) fun i => ?_
    cases ε i
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
    · exact MeasurePreserving.id (volume : Measure ℝ)
  have mc : MeasurableSet Cor := by
    have : Cor = (⋂ i, {p : Fin 3 → ℝ | 0 < p i}) ∩ {p | p 0 + p 1 + p 2 < 1} := by ext p; simp [Cor]
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  have sub : {p : Fin 3 → ℝ | ∑ i, |p i| ^ (1 : ℝ) < 1} ⊆ (⋃ i, {p | p i = 0}) ∪ ⋃ ε, σ ε ⁻¹' Cor := by
    intro p hp
    simp only [Set.mem_ofPred_eq, rpow_one, Fin.sum_univ_three] at hp
    by_cases h0 : ∃ i, p i = 0
    · exact Or.inl (Set.mem_iUnion.2 h0)
    · push Not at h0
      refine Or.inr (Set.mem_iUnion.2 ⟨fun i => decide (0 < p i), ?_⟩)
      have e : ∀ i, σ (fun i => decide (0 < p i)) p i = |p i| := by
        intro i
        by_cases h1 : 0 < p i
        · simp [σ, h1, abs_of_pos h1]
        · have : p i < 0 := lt_of_le_of_ne (not_lt.1 h1) (h0 i)
          simp [σ, h1, abs_of_neg this]
      exact ⟨fun i => by rw [e]; exact abs_pos.2 (h0 i), by rw [e, e, e]; exact hp⟩
  have null : volume (⋃ i, {p : Fin 3 → ℝ | p i = 0}) = 0 :=
    measure_iUnion_null fun i => Measure.pi_hyperplane _ i 0
  have h1 : ENNReal.ofReal (8 * (1 / 6)) ≤ 8 * volume Cor := by
    rw [← h]
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    rw [null, zero_add]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    simp_rw [(mp _).measure_preimage mc.nullMeasurableSet]
    rw [tsum_fintype, sum_const, Finset.card_univ]
    simp
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 8 = 8 by simp] at h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1

/-- The open pyramid over a face. -/
def pyr (x y w : E) : Set E :=
  {n | 0 < det n y w ∧ 0 < det x n w ∧ 0 < det x y n ∧ det n y w + det x n w + det x y n < det x y w}

lemma det_cont : (Continuous fun n : E => det n y w) ∧ (Continuous fun n : E => det x n w) ∧
    Continuous fun n : E => det x y n := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold det <;> fun_prop

lemma pyr_meas (x y w : E) : MeasurableSet (pyr x y w) := by
  obtain ⟨h1, h2, h3⟩ := det_cont (x := x) (y := y) (w := w)
  exact (measurableSet_lt measurable_const h1.measurable).inter ((measurableSet_lt measurable_const h2.measurable).inter
    ((measurableSet_lt measurable_const h3.measurable).inter
      (measurableSet_lt ((h1.add h2).add h3).measurable measurable_const)))

lemma pyr_vol (h : 0 < det x y w) : ENNReal.ofReal (det x y w / 6) ≤ volume (pyr x y w) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x 0, y 0, w 0; x 1, y 1, w 1; x 2, y 2, w 2]
  have dM : M.det = det x y w := by
    rw [Matrix.det_fin_three]; simp [M, det]; ring
  have e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : volume (Matrix.toLin' M '' Cor) = ENNReal.ofReal (det x y w) * volume Cor := by
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', dM, abs_of_pos h]
  have h2 : Matrix.toLin' M '' Cor ⊆ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' pyr x y w := by
    rintro _ ⟨p, ⟨p0, p1⟩, rfl⟩
    have c0 := p0 0
    have c1 := p0 1
    have c2 := p0 2
    obtain ⟨n, hn⟩ : ∃ n, n = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (Matrix.toLin' M p) := ⟨_, rfl⟩
    have n0 : n 0 = x 0 * p 0 + y 0 * p 1 + w 0 * p 2 := by
      rw [hn]; simp [M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    have n1 : n 1 = x 1 * p 0 + y 1 * p 1 + w 1 * p 2 := by
      rw [hn]; simp [M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    have n2 : n 2 = x 2 * p 0 + y 2 * p 1 + w 2 * p 2 := by
      rw [hn]; simp [M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    have e1 : det n y w = p 0 * det x y w := by simp only [det, n0, n1, n2]; ring
    have e2 : det x n w = p 1 * det x y w := by simp only [det, n0, n1, n2]; ring
    have e3 : det x y n = p 2 * det x y w := by simp only [det, n0, n1, n2]; ring
    rw [Set.mem_preimage, ← hn]
    refine ⟨by rw [e1]; positivity, by rw [e2]; positivity, by rw [e3]; positivity, ?_⟩
    rw [e1, e2, e3]; nlinarith
  have h3 : volume ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' pyr x y w) = volume (pyr x y w) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.measure_preimage
      (pyr_meas x y w).nullMeasurableSet
  calc ENNReal.ofReal (det x y w / 6) = ENNReal.ofReal (det x y w) * ENNReal.ofReal (1 / 6) := by
        rw [← ENNReal.ofReal_mul h.le]; congr 1; ring
    _ ≤ ENNReal.ofReal (det x y w) * volume Cor := by gcongr; exact cor_vol
    _ ≤ volume (pyr x y w) := by rw [← h1, ← h3]; exact measure_mono h2

/-- The pyramids are inside the ball. -/
lemma pyr_ball (C : Conf X R) (h : Face X x y w) : pyr x y w ⊆ Metric.ball 0 R := by
  rintro n ⟨h1, h2, h3, h4⟩
  have d0 := h.out C
  have e : det x y w • n = det n y w • x + det x n w • y + det x y n • w := by
    ext i; fin_cases i <;> simp [det] <;> ring
  have h5 : ‖det x y w • n‖ ≤ (det n y w + det x n w + det x y n) * R := by
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, C.norm h.hx, C.norm h.hy, C.norm h.hw, Real.norm_of_nonneg h1.le,
      Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h3.le]
    linarith
  rw [norm_smul, Real.norm_of_nonneg d0.le] at h5
  have h6 := mul_lt_mul_of_pos_right h4 C.R0
  rw [mem_ball_zero_iff]
  exact lt_of_mul_lt_mul_left (h5.trans_lt h6) d0.le

/-- The pyramids of different faces do not overlap. -/
lemma pyr_disj (C : Conf X R) {x' y' w' n : E} (h : Face X x y w) (h' : Face X x' y' w') (hn : n ∈ pyr x y w)
    (hn' : n ∈ pyr x' y' w') : (x', y', w') = (x, y, w) ∨ (x', y', w') = (y, w, x) ∨ (x', y', w') = (w, x, y) := by
  have key : ∀ x y w x' y' w' : E, Face X x y w → Face X x' y' w' → n ∈ pyr x y w → n ∈ pyr x' y' w' →
      (det n y w + det x n w + det x y n) * det x' y' w' - (det n y' w' + det x' n w' + det x' y' n) * det x y w =
        det n y' w' * above x y w x' + det x' n w' * above x y w y' + det x' y' n * above x y w w' := by
    intro x y w x' y' w' _ _ _ _
    simp only [above, det, PiLp.sub_apply]; ring
  obtain ⟨a1, a2, a3, a4⟩ := id hn
  obtain ⟨b1, b2, b3, b4⟩ := id hn'
  have k1 := key x y w x' y' w' h h' hn hn'
  have k2 := key x' y' w' x y w h' h hn' hn
  have c1 := mul_nonneg b1.le (neg_nonneg.2 (h.below' h'.hx))
  have c2 := mul_nonneg b2.le (neg_nonneg.2 (h.below' h'.hy))
  have c3 := mul_nonneg b3.le (neg_nonneg.2 (h.below' h'.hw))
  have d1 := mul_nonneg a1.le (neg_nonneg.2 (h'.below' h.hx))
  have d2 := mul_nonneg a2.le (neg_nonneg.2 (h'.below' h.hy))
  have d3 := mul_nonneg a3.le (neg_nonneg.2 (h'.below' h.hw))
  have z1 : det n y' w' * -above x y w x' = 0 := by linarith
  have z2 : det x' n w' * -above x y w y' = 0 := by linarith
  have z3 : det x' y' n * -above x y w w' = 0 := by linarith
  have corner : ∀ z ∈ X, above x y w z = 0 → z = x ∨ z = y ∨ z = w := by
    intro z hz h0
    by_contra hh
    push Not at hh
    exact (h.below z hz hh.1 hh.2.1 hh.2.2).ne h0
  have e1 := corner x' h'.hx (by linarith [(mul_eq_zero.1 z1).resolve_left b1.ne'])
  have e2 := corner y' h'.hy (by linarith [(mul_eq_zero.1 z2).resolve_left b2.ne'])
  have e3 := corner w' h'.hw (by linarith [(mul_eq_zero.1 z3).resolve_left b3.ne'])
  have o := h.out C
  have o' := h'.out C
  have n1 := h'.xy
  have n2 := h'.xw
  have n3 := h'.yw
  rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;> rcases e3 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl n1
    | exact absurd rfl n2
    | exact absurd rfl n3
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | (exfalso; simp only [det] at o o'; linarith)

/-- The sum of the volumes of the pyramids; each is counted three times. -/
theorem det_sum (C : Conf X R) : ∑ f ∈ flags X, det f.1 f.2.1 f.2.2 ≤ 24 * π * R ^ 3 := by
  classical
  have R0 := C.R0
  have h1 : ∀ f ∈ flags X, ENNReal.ofReal (det f.1 f.2.1 f.2.2 / 6) ≤ volume (pyr f.1 f.2.1 f.2.2) := by
    rintro ⟨x, y, w⟩ hf; exact pyr_vol ((mem_flags.1 hf).out C)
  have h2 : ∑ f ∈ flags X, volume (pyr f.1 f.2.1 f.2.2) ≤ 3 * volume (Metric.ball (0 : E) R) := by
    have e : ∀ f : E × E × E, volume (pyr f.1 f.2.1 f.2.2) = ∫⁻ n, (pyr f.1 f.2.1 f.2.2).indicator (fun _ => 1) n := fun f => by
      rw [lintegral_indicator (pyr_meas _ _ _)]; simp
    simp_rw [e]
    rw [← lintegral_finsetSum _ fun f _ => measurable_const.indicator (pyr_meas _ _ _)]
    have e2 : 3 * volume (Metric.ball (0 : E) R) = ∫⁻ n, (Metric.ball (0 : E) R).indicator (fun _ => 3) n := by
      rw [lintegral_indicator measurableSet_ball]; simp
    rw [e2]
    refine lintegral_mono fun n => ?_
    by_cases hn : ∃ f ∈ flags X, n ∈ pyr f.1 f.2.1 f.2.2
    · obtain ⟨⟨x, y, w⟩, hf, hn⟩ := hn
      have h := mem_flags.1 hf
      rw [Set.indicator_of_mem (pyr_ball C h hn)]
      have : ∑ f ∈ flags X, (pyr f.1 f.2.1 f.2.2).indicator (fun _ => (1 : ENNReal)) n ≤
          ∑ f ∈ ({(x, y, w), (y, w, x), (w, x, y)} : Finset (E × E × E)), 1 := by
        simp only [Set.indicator_apply]
        rw [← sum_filter]
        refine sum_le_sum_of_subset ?_
        rintro ⟨x', y', w'⟩ hf'
        obtain ⟨m1, m2⟩ := mem_filter.1 hf'
        have := pyr_disj C h (mem_flags.1 m1) hn m2
        simpa using this
      refine this.trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_three
    · push Not at hn
      rw [sum_eq_zero fun f hf => Set.indicator_of_notMem (hn f hf) _]
      exact zero_le
  have h3 := (sum_le_sum h1).trans h2
  rw [← ENNReal.ofReal_sum_of_nonneg fun f hf => by
    have := (mem_flags.1 (show (f.1, f.2.1, f.2.2) ∈ flags X from hf)).out C; positivity,
    EuclideanSpace.volume_ball_fin_three, show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_pow R0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← sum_div] at h3
  linarith

/-- The total area of the faces; each is counted three times. -/
theorem area_sum (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) :
    (R - 2 / R) * ∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ ≤ 24 * π * R ^ 3 := by
  refine le_trans ?_ (det_sum C)
  rw [mul_sum]
  refine sum_le_sum ?_
  rintro ⟨x, y, w⟩ hf
  exact (height C hR sat (mem_flags.1 hf)).le

end

end CirclePacking.Sphere
