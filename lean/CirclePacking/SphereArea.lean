import CirclePacking.SphereTriangle

/-!
# The total area of the faces

The faces together are not larger than the sphere: `area_sum`. The cone over a face is weighed with
`(1 + ‖z‖) exp (-‖z‖)`, in units of the radius. The cones do not overlap (`cone_disj`), so together they weigh at most
`32 π R³`. The weight of one cone is bounded from below by a tangent (`tangent`) to a function that can be integrated exactly
(`low_int`); the bound is at least `8 R` times the area of the face (`face_area`).
-/

namespace CirclePacking.Sphere

open Real Finset MeasureTheory Turning Set

noncomputable section

variable {X : Finset E} {R : ℝ} {x y w : E}

/-! ### The tangent -/

lemma tangent {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) : (1 + m + m ^ 2 / 2 - r ^ 2 / 2) * exp (-m) ≤ (1 + r) * exp (-r) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun r => (1 + r) * exp (-r) + r ^ 2 / 2 * exp (-m) := ⟨_, rfl⟩
  have d : ∀ r, HasDerivAt ψ (r * (exp (-m) - exp (-r))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-r)) r := by
      simpa using (hasDerivAt_neg r).exp
    have h2 : HasDerivAt (fun r : ℝ => 1 + r) 1 r := (hasDerivAt_id r).const_add 1
    have h3 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * exp (-m)) (r * exp (-m)) r := by
      have := ((hasDerivAt_pow 2 r).div_const 2).mul_const (exp (-m))
      convert! this using 1; push_cast; ring
    rw [hψ]
    convert! (h2.mul h1).add h3 using 1; ring
  have cont : Continuous ψ := continuous_iff_continuousAt.2 fun r => (d r).continuousAt
  have goal : ψ m ≤ ψ r := by
    rcases le_total r m with h | h
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 m) cont.continuousOn (fun z _ => (d z).differentiableAt.differentiableWithinAt)
        (fun z hz => ?_) ⟨hr, h⟩ ⟨hm, le_rfl⟩ h
      rw [interior_Icc] at hz
      rw [(d z).deriv]
      have : exp (-m) ≤ exp (-z) := exp_le_exp.2 (by linarith [hz.2])
      exact mul_nonpos_of_nonneg_of_nonpos hz.1.le (by linarith)
    · refine monotoneOn_of_deriv_nonneg (convex_Ici m) cont.continuousOn (fun z _ => (d z).differentiableAt.differentiableWithinAt)
        (fun z hz => ?_) self_mem_Ici h h
      rw [interior_Ici] at hz
      rw [(d z).deriv]
      have hz' : m < z := hz
      have : exp (-z) ≤ exp (-m) := exp_le_exp.2 (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
  rw [hψ] at goal; simp only at goal
  linarith

/-! ### Exact integrals -/

/-- `t ^ n exp (-κ t)` for `t > 0`. -/
def g (κ : ℝ) (n : ℕ) (t : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun t => t ^ n * exp (-(κ * t))) t

lemma g_int {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∫ t, g κ n t = n.factorial / κ ^ (n + 1) := by
  unfold g
  rw [integral_indicator measurableSet_Ioi]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := κ) (by positivity) hκ
  rw [Gamma_nat_eq_factorial] at h
  have e : (1 / κ) ^ ((n : ℝ) + 1) = 1 / κ ^ (n + 1) := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast, one_div_pow]
  rw [e] at h
  have e2 : ∫ t in Ioi (0 : ℝ), t ^ n * exp (-(κ * t)) = ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * exp (-(κ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [add_sub_cancel_right, rpow_natCast]
  rw [e2, h]; ring

/-- A monomial times the exponential, on the positive octant. -/
def mo (κ : ℝ) (i j k : ℕ) (p : Fin 3 → ℝ) : ℝ := g κ i (p 0) * g κ j (p 1) * g κ k (p 2)

lemma mo_int {κ : ℝ} (hκ : 0 < κ) (i j k : ℕ) : Integrable (mo κ i j k) ∧
    ∫ p, mo κ i j k p = i.factorial * j.factorial * k.factorial / κ ^ (i + j + k + 3) := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun l : Fin 3 => g κ (![i, j, k] l))
  simp only [Fin.prod_univ_three] at h
  have e : ∫ p, mo κ i j k p = i.factorial * j.factorial * k.factorial / κ ^ (i + j + k + 3) := by
    unfold mo
    refine h.trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [g_int hκ, g_int hκ, g_int hκ, div_mul_div_comm, div_mul_div_comm]
    congr 1; ring
  refine ⟨Integrable.of_integral_ne_zero ?_, e⟩
  rw [e]
  have := i.factorial_pos
  have := j.factorial_pos
  have := k.factorial_pos
  positivity

/-- The lower function; `A, B, C` are the squares of the sides. -/
def low (κ A B C : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  mo κ 0 0 0 p + κ * (mo κ 1 0 0 p + mo κ 0 1 0 p + mo κ 0 0 1 p) +
    (κ ^ 2 - 1) / 2 * (mo κ 2 0 0 p + mo κ 0 2 0 p + mo κ 0 0 2 p) +
    (κ ^ 2 - 1 + C / 2) * mo κ 1 1 0 p + (κ ^ 2 - 1 + A / 2) * mo κ 0 1 1 p + (κ ^ 2 - 1 + B / 2) * mo κ 1 0 1 p

lemma low_int {κ : ℝ} (hκ : 0 < κ) (A B C : ℝ) : Integrable (low κ A B C) ∧
    ∫ p, low κ A B C p = (10 * κ ^ 2 - (12 - (A + B + C)) / 2) / κ ^ 5 := by
  have I := fun i j k => (mo_int hκ i j k).1
  have V := fun i j k => (mo_int hκ i j k).2
  have a1 := ((I 1 0 0).add (I 0 1 0)).add (I 0 0 1)
  have a2 := ((I 2 0 0).add (I 0 2 0)).add (I 0 0 2)
  have b1 := (I 0 0 0).add (a1.const_mul κ)
  have b2 := b1.add (a2.const_mul ((κ ^ 2 - 1) / 2))
  have b3 := b2.add ((I 1 1 0).const_mul (κ ^ 2 - 1 + C / 2))
  have b4 := b3.add ((I 0 1 1).const_mul (κ ^ 2 - 1 + A / 2))
  have b5 := b4.add ((I 1 0 1).const_mul (κ ^ 2 - 1 + B / 2))
  refine ⟨b5, ?_⟩
  have e := integral_add b4 ((I 1 0 1).const_mul (κ ^ 2 - 1 + B / 2))
  rw [integral_add' b3 ((I 0 1 1).const_mul (κ ^ 2 - 1 + A / 2)), integral_add' b2 ((I 1 1 0).const_mul (κ ^ 2 - 1 + C / 2)),
    integral_add' b1 (a2.const_mul ((κ ^ 2 - 1) / 2)), integral_add' (I 0 0 0) (a1.const_mul κ)] at e
  simp only [integral_const_mul] at e
  rw [integral_add' ((I 1 0 0).add (I 0 1 0)) (I 0 0 1), integral_add' (I 1 0 0) (I 0 1 0),
    integral_add' ((I 2 0 0).add (I 0 2 0)) (I 0 0 2), integral_add' (I 2 0 0) (I 0 2 0)] at e
  simp only [V] at e
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · norm_num [Nat.factorial]; field_simp; ring

/-! ### Cones -/

/-- The open cone over a face. -/
def cone (x y w : E) : Set E := {n | 0 < det n y w ∧ 0 < det x n w ∧ 0 < det x y n}

lemma cone_meas (x y w : E) : MeasurableSet (cone x y w) := by
  have h1 : Continuous fun n : E => det n y w := by unfold det; fun_prop
  have h2 : Continuous fun n : E => det x n w := by unfold det; fun_prop
  have h3 : Continuous fun n : E => det x y n := by unfold det; fun_prop
  exact (measurableSet_lt measurable_const h1.measurable).inter ((measurableSet_lt measurable_const h2.measurable).inter
    (measurableSet_lt measurable_const h3.measurable))

/-- The cones over different faces do not overlap. -/
lemma cone_disj (C : Conf X R) {x' y' w' n : E} (h : Face X x y w) (h' : Face X x' y' w') (hn : n ∈ cone x y w)
    (hn' : n ∈ cone x' y' w') : (x', y', w') = (x, y, w) ∨ (x', y', w') = (y, w, x) ∨ (x', y', w') = (w, x, y) := by
  have key : ∀ x y w x' y' w' : E,
      (det n y w + det x n w + det x y n) * det x' y' w' - (det n y' w' + det x' n w' + det x' y' n) * det x y w =
        det n y' w' * above x y w x' + det x' n w' * above x y w y' + det x' y' n * above x y w w' := by
    intro x y w x' y' w'
    simp only [above, det, PiLp.sub_apply]; ring
  obtain ⟨a1, a2, a3⟩ := id hn
  obtain ⟨b1, b2, b3⟩ := id hn'
  have k1 := key x y w x' y' w'
  have k2 := key x' y' w' x y w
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

/-- The weight of a point. -/
def F (R : ℝ) (z : E) : ℝ := (1 + ‖z‖ / R) * exp (-(‖z‖ / R))

lemma F_pos (hR : 0 < R) (z : E) : 0 < F R z := by unfold F; positivity

lemma F_int (hR : 0 < R) : Integrable (F R) ∧ ∫ z, F R z = 32 * π * R ^ 3 := by
  have hp := pi_pos
  have h := integral_fun_norm_addHaar (volume : Measure E) (fun t : ℝ => (1 + t / R) * exp (-(t / R)))
  have hk : (0 : ℝ) < 1 / R := by positivity
  have g2 := g_int hk 2
  have g3 := g_int hk 3
  have i2 : Integrable (g (1 / R) 2) := Integrable.of_integral_ne_zero (by rw [g2]; positivity)
  have i3 : Integrable (g (1 / R) 3) := Integrable.of_integral_ne_zero (by rw [g3]; positivity)
  have e : ∫ t in Ioi (0 : ℝ), t ^ 2 * ((1 + t / R) * exp (-(t / R))) = 8 * R ^ 3 := by
    have : ∫ t in Ioi (0 : ℝ), t ^ 2 * ((1 + t / R) * exp (-(t / R))) = ∫ t, (g (1 / R) 2 t + 1 / R * g (1 / R) 3 t) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      unfold g
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem ht]
        rw [show 1 / R * t = t / R by ring]; ring
      · simp only [indicator_of_notMem ht]; ring
    rw [this, integral_add i2 (i3.const_mul _), integral_const_mul, g2, g3]
    norm_num [Nat.factorial]; field_simp; norm_num
  have d : Module.finrank ℝ E = 3 := by simp [E]
  have v : ∫ z, F R z = 32 * π * R ^ 3 := by
    refine h.trans ?_
    rw [d, ball_real]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [show 3 - 1 = 2 from rfl, e]; push_cast; ring
  exact ⟨Integrable.of_integral_ne_zero (by rw [v]; positivity), v⟩

/-- The weight of a cone in the coordinates of its three edges. -/
lemma cone_int (hR : 0 < R) (h : 0 < det x y w) : Integrable (fun p : Fin 3 → ℝ => (cone x y w).indicator (F R) (p 0 • x + p 1 • y + p 2 • w)) ∧
    ∫ z, (cone x y w).indicator (F R) z = det x y w * ∫ p : Fin 3 → ℝ, (cone x y w).indicator (F R) (p 0 • x + p 1 • y + p 2 • w) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x 0, y 0, w 0; x 1, y 1, w 1; x 2, y 2, w 2]
  have dM : M.det = det x y w := by
    rw [Matrix.det_fin_three]; simp [M, det]; ring
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have mp : MeasurePreserving e := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hL : ∀ p : Fin 3 → ℝ, e (Matrix.toLin' M p) = p 0 • x + p 1 • y + p 2 • w := by
    intro p; ext i
    fin_cases i <;> simp [e, M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three] <;> ring
  obtain ⟨f, hf⟩ : ∃ f, f = (cone x y w).indicator (F R) := ⟨_, rfl⟩
  have fi : Integrable f := by rw [hf]; exact (F_int hR).1.indicator (cone_meas x y w)
  have gi : Integrable (f ∘ e) := (mp.integrable_comp_emb e.measurableEmbedding).2 fi
  have gv : ∫ z, f (e z) = ∫ z, f z := mp.integral_comp e.measurableEmbedding f
  have mm := map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [dM]; exact h.ne')
  have me : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have ni : Integrable (f ∘ e) (Measure.map (Matrix.toLin' M) volume) := by
    rw [mm]; exact gi.smul_measure ENNReal.ofReal_ne_top
  have q := integral_map me.aemeasurable ni.aestronglyMeasurable
  have q2 := ni.comp_measurable me
  rw [mm, integral_smul_measure, dM, abs_of_pos (inv_pos.2 h), ENNReal.toReal_ofReal (inv_pos.2 h).le, smul_eq_mul] at q
  simp only [Function.comp_def, hL] at q q2
  rw [gv] at q
  rw [← hf]
  exact ⟨q2, by rw [← q]; field_simp⟩

/-- The lower function is below the weight. -/
lemma low_le (C : Conf X R) (h : Face X x y w) {κ : ℝ} (hκ : 0 < κ) (p : Fin 3 → ℝ) :
    low κ (‖w - y‖ ^ 2 / R ^ 2) (‖x - w‖ ^ 2 / R ^ 2) (‖y - x‖ ^ 2 / R ^ 2) p ≤
      (cone x y w).indicator (F R) (p 0 • x + p 1 • y + p 2 • w) := by
  have R0 := C.R0
  have d0 := h.out C
  obtain ⟨z, hz⟩ : ∃ z, z = p 0 • x + p 1 • y + p 2 • w := ⟨_, rfl⟩
  have c1 : det z y w = p 0 * det x y w := by rw [hz]; simp [det]; ring
  have c2 : det x z w = p 1 * det x y w := by rw [hz]; simp [det]; ring
  have c3 : det x y z = p 2 * det x y w := by rw [hz]; simp [det]; ring
  by_cases hp : 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2
  · obtain ⟨p0, p1, p2⟩ := hp
    have mem : z ∈ cone x y w := ⟨by rw [c1]; positivity, by rw [c2]; positivity, by rw [c3]; positivity⟩
    rw [← hz, indicator_of_mem mem]
    have m : ∀ i j k, mo κ i j k p = p 0 ^ i * p 1 ^ j * p 2 ^ k * exp (-(κ * (p 0 + p 1 + p 2))) := by
      intro i j k
      unfold mo g
      rw [indicator_of_mem (show p 0 ∈ Ioi (0 : ℝ) from p0), indicator_of_mem (show p 1 ∈ Ioi (0 : ℝ) from p1),
        indicator_of_mem (show p 2 ∈ Ioi (0 : ℝ) from p2),
        show -(κ * (p 0 + p 1 + p 2)) = -(κ * p 0) + -(κ * p 1) + -(κ * p 2) by ring, exp_add, exp_add]
      ring
    have t := tangent (r := ‖z‖ / R) (m := κ * (p 0 + p 1 + p 2)) (by positivity) (by positivity)
    have nz : (‖z‖ / R) ^ 2 = (p 0 + p 1 + p 2) ^ 2 - p 0 * p 1 * (‖y - x‖ ^ 2 / R ^ 2) - p 1 * p 2 * (‖w - y‖ ^ 2 / R ^ 2) -
        p 0 * p 2 * (‖x - w‖ ^ 2 / R ^ 2) := by
      have r1 := C.round x h.hx
      have r2 := C.round y h.hy
      have r3 := C.round w h.hw
      have e : ‖z‖ ^ 2 = (p 0 + p 1 + p 2) ^ 2 * R ^ 2 - p 0 * p 1 * ‖y - x‖ ^ 2 - p 1 * p 2 * ‖w - y‖ ^ 2 -
          p 0 * p 2 * ‖x - w‖ ^ 2 := by
        have e1 : dot z z = (p 0 + p 1 + p 2) * (p 0 * dot x x + p 1 * dot y y + p 2 * dot w w) - p 0 * p 1 * dot (y - x) (y - x) -
            p 1 * p 2 * dot (w - y) (w - y) - p 0 * p 2 * dot (x - w) (x - w) := by rw [hz]; simp [dot]; ring
        rw [norm_sq, norm_sq, norm_sq, norm_sq, e1, r1, r2, r3]; ring
      rw [div_pow, e]; field_simp
    refine le_trans (le_of_eq ?_) t
    rw [nz]; unfold low; simp only [m]; ring
  · have nm : z ∉ cone x y w := by
      rintro ⟨h1, h2, h3⟩
      rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
      exact hp ⟨pos_of_mul_pos_left h1 d0.le, pos_of_mul_pos_left h2 d0.le, pos_of_mul_pos_left h3 d0.le⟩
    rw [← hz, indicator_of_notMem nm]
    have m : ∀ i j k, mo κ i j k p = 0 := by
      intro i j k
      unfold mo g
      by_cases a : 0 < p 0
      · by_cases b : 0 < p 1
        · have c : ¬ 0 < p 2 := fun c => hp ⟨a, b, c⟩
          rw [indicator_of_notMem (show p 2 ∉ Ioi (0 : ℝ) from c)]; ring
        · rw [indicator_of_notMem (show p 1 ∉ Ioi (0 : ℝ) from b)]; ring
      · rw [indicator_of_notMem (show p 0 ∉ Ioi (0 : ℝ) from a)]; ring
    unfold low; simp only [m]; linarith

/-- The sum of the squares of the sides, against the square of the diameter of the circle. -/
lemma squares {A B D' : ℝ} (hA : π / 6 ≤ A) (hB : π / 6 ≤ B) (hC : π / 6 ≤ D') (s : A + B + D' = π) :
    5 / 4 ≤ sin A ^ 2 + sin B ^ 2 + sin D' ^ 2 := by
  have hp := pi_pos
  have lo : ∀ t, π / 6 ≤ t → t ≤ 2 * π / 3 → 1 / 4 ≤ sin t ^ 2 := by
    intro t h1 h2
    have : cos t ^ 2 ≤ 3 / 4 := by
      have a1 : cos t ≤ √3 / 2 := by
        rw [← cos_pi_div_six]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
      have a2 : -(√3 / 2) ≤ cos t := by
        rw [← cos_pi_div_six, ← cos_pi_sub]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
      nlinarith
    have := sin_sq_add_cos_sq t; linarith
  have hi : ∀ t, π / 3 ≤ t → t ≤ 2 * π / 3 → 3 / 4 ≤ sin t ^ 2 := by
    intro t h1 h2
    have : cos t ^ 2 ≤ 1 / 4 := by
      have a1 : cos t ≤ 1 / 2 := by
        rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
      have a2 : -(1 / 2) ≤ cos t := by
        rw [← cos_pi_div_three, ← cos_pi_sub]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      nlinarith
    have := sin_sq_add_cos_sq t; linarith
  have l1 := lo A hA (by linarith)
  have l2 := lo B hB (by linarith)
  have l3 := lo D' hC (by linarith)
  by_cases h1 : π / 3 ≤ A
  · have := hi A h1 (by linarith); linarith
  · by_cases h2 : π / 3 ≤ B
    · have := hi B h2 (by linarith); linarith
    · have := hi D' (by linarith) (by linarith); linarith

lemma rho_small {R S d ρ : ℝ} (hR : 2.6 ≤ R) (S0 : 0 < S) (hh : (R - 2 / R) * S < d) (dq : d ^ 2 = R ^ 2 * S ^ 2 * (1 - ρ)) :
    ρ ≤ 0.51 := by
  have R0 : 0 < R := by linarith
  have R20 : 0 < R ^ 2 := by positivity
  have r1 : 0 < R - 2 / R := by
    have : 2 / R < 1 := by rw [div_lt_one R0]; linarith
    linarith
  have r2 : (R - 2 / R) ^ 2 * S ^ 2 < d ^ 2 := by
    rw [← mul_pow]; exact pow_lt_pow_left₀ hh (by positivity) two_ne_zero
  rw [dq] at r2
  have r3 : (R - 2 / R) ^ 2 < R ^ 2 * (1 - ρ) := lt_of_mul_lt_mul_right (by linarith) (sq_nonneg S)
  have r4 : (R - 2 / R) ^ 2 = R ^ 2 - 4 + 4 / R ^ 2 := by field_simp; ring
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / R ^ 2 := ⟨_, rfl⟩
  have v1 : v * R ^ 2 = 1 := by rw [hv]; field_simp
  have v2 : v ≤ 0.148 := by rw [hv, div_le_iff₀ R20]; nlinarith
  have v0 : 0 < v := by rw [hv]; positivity
  rw [r4, show 4 / R ^ 2 = 4 * v by rw [hv]; ring] at r3
  have r5 := mul_lt_mul_of_pos_left r3 v0
  have e1 : v * (R ^ 2 - 4 + 4 * v) = 1 - 4 * v + 4 * v ^ 2 := by linear_combination v1
  have e2 : v * (R ^ 2 * (1 - ρ)) = 1 - ρ := by linear_combination (1 - ρ) * v1
  rw [e1, e2] at r5
  nlinarith

lemma cube_le {q ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 0.51) (q0 : 0 < q) (q1 : q ≤ 1 - 5 / 12 * ρ) : q ^ 3 ≤ 1 - ρ := by
  refine (pow_le_pow_left₀ q0.le q1 3).trans ?_
  have e : 1 - ρ - (1 - 5 / 12 * ρ) ^ 3 = ρ * (1 / 4 - 25 / 48 * ρ + 125 / 1728 * ρ ^ 2) := by ring
  have : 0 ≤ ρ * (1 / 4 - 25 / 48 * ρ + 125 / 1728 * ρ ^ 2) := mul_nonneg ρ0.le (by nlinarith [sq_nonneg (ρ - 0.51)])
  linarith

/-- The cone over a face weighs at least `8 R` times the area of the face. -/
theorem face_area (C : Conf X R) (hR : 2.6 ≤ R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) (h : Face X x y w) :
    4 * R * ‖nor x y w‖ ≤ ∫ z, (cone x y w).indicator (F R) z := by
  have R0 := C.R0
  have R2 : 2 < R := by linarith
  have d0 := h.out C
  have S0 := nor_pos C h
  obtain ⟨D, D0, D4, h1, h2, h3, h4⟩ := h.sines C R2 sat
  have sq := squares (h.angle_ge C R2 sat sep) (h.rot.angle_ge C R2 sat sep) (h.rot.rot.angle_ge C R2 sat sep) (ang_sum h)
  have ci := circum C h
  have hh := height C R2 sat h
  obtain ⟨S, hS⟩ : ∃ S, S = ‖nor x y w‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = det x y w := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = D ^ 2 / (4 * R ^ 2) := ⟨_, rfl⟩
  have ab : ‖w - y‖ * ‖x - w‖ * ‖y - x‖ = D * S := by rw [hS, ← h4, h1, h2, h3]; ring
  rw [ab, ← hS, ← hd] at ci
  rw [← hS, ← hd] at hh
  rw [← hS] at S0 ⊢
  rw [← hd] at d0
  have R20 : 0 < R ^ 2 := by positivity
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have dq : d ^ 2 = R ^ 2 * S ^ 2 * (1 - ρ) := by rw [hρ]; field_simp; linarith
  have ρ1 : ρ ≤ 0.51 := rho_small hR S0 hh dq
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖w - y‖ ^ 2 / R ^ 2 + ‖x - w‖ ^ 2 / R ^ 2 + ‖y - x‖ ^ 2 / R ^ 2 := ⟨_, rfl⟩
  have σ1 : 5 * ρ ≤ σ := by
    have e : σ = 4 * ρ * (sin (ang x y w) ^ 2 + sin (ang y w x) ^ 2 + sin (ang w x y) ^ 2) := by
      rw [hσ, hρ, h1, h2, h3]; field_simp
    rw [e]; nlinarith
  have σ2 : σ ≤ 12 * ρ := by
    have e : σ = 4 * ρ * (sin (ang x y w) ^ 2 + sin (ang y w x) ^ 2 + sin (ang w x y) ^ 2) := by
      rw [hσ, hρ, h1, h2, h3]; field_simp
    rw [e]; nlinarith [sin_sq_le_one (ang x y w), sin_sq_le_one (ang y w x), sin_sq_le_one (ang w x y)]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - σ / 12 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; linarith
  have q1 : q ≤ 1 - 5 / 12 * ρ := by rw [hq]; linarith
  have q3 : q ^ 3 ≤ 1 - ρ := cube_le ρ0 ρ1 q0 q1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √q := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact sqrt_pos.2 q0
  have κ2 : κ ^ 2 = q := by rw [hκ]; exact sq_sqrt q0.le
  obtain ⟨ci1, ci2⟩ := cone_int (x := x) (y := y) (w := w) R0 (by rw [← hd]; exact d0)
  obtain ⟨l1, l2⟩ := low_int κ0 (‖w - y‖ ^ 2 / R ^ 2) (‖x - w‖ ^ 2 / R ^ 2) (‖y - x‖ ^ 2 / R ^ 2)
  have m := integral_mono l1 ci1 (low_le C h κ0)
  rw [l2, ← hσ] at m
  have e1 : (10 * κ ^ 2 - (12 - σ) / 2) / κ ^ 5 = 4 / κ ^ 3 := by
    have : (12 - σ) / 2 = 6 * κ ^ 2 := by rw [κ2, hq]; ring
    rw [this]; field_simp; ring
  rw [e1] at m
  rw [ci2, ← hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m d0.le)
  have e2 : R * S * κ ^ 3 ≤ d := by
    refine le_of_sq_le_sq ?_ d0.le
    have : (R * S * κ ^ 3) ^ 2 = R ^ 2 * S ^ 2 * q ^ 3 := by rw [← κ2]; ring
    rw [this, dq]; exact mul_le_mul_of_nonneg_left q3 (by positivity)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-- **The faces together are not larger than the sphere.** Each face is counted three times, with twice its area. -/
theorem area_sum (C : Conf X R) (hR : 2.6 ≤ R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    ∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ ≤ 24 * π * R ^ 2 := by
  classical
  have R0 := C.R0
  obtain ⟨Fi, Fv⟩ := F_int R0
  have ii : ∀ f ∈ flags X, Integrable ((cone f.1 f.2.1 f.2.2).indicator (F R)) :=
    fun f _ => Fi.indicator (cone_meas _ _ _)
  have h1 : ∑ f ∈ flags X, 4 * R * ‖nor f.1 f.2.1 f.2.2‖ ≤ ∑ f ∈ flags X, ∫ z, (cone f.1 f.2.1 f.2.2).indicator (F R) z := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf; exact face_area C hR sat sep (mem_flags.1 hf)
  rw [← integral_finsetSum _ ii, ← mul_sum] at h1
  have h2 : ∫ z, ∑ f ∈ flags X, (cone f.1 f.2.1 f.2.2).indicator (F R) z ≤ ∫ z, 3 * F R z := by
    refine integral_mono (integrable_finsetSum _ ii) (Fi.const_mul 3) fun n => ?_
    have Fn := F_pos R0 n
    by_cases hn : ∃ f ∈ flags X, n ∈ cone f.1 f.2.1 f.2.2
    · obtain ⟨⟨x, y, w⟩, hf, hn⟩ := hn
      have h := mem_flags.1 hf
      have : ∑ f ∈ flags X, (cone f.1 f.2.1 f.2.2).indicator (F R) n ≤
          ∑ f ∈ ({(x, y, w), (y, w, x), (w, x, y)} : Finset (E × E × E)), F R n := by
        simp only [indicator_apply]
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Fn.le
        rintro ⟨x', y', w'⟩ hf'
        obtain ⟨m1, m2⟩ := mem_filter.1 hf'
        have := cone_disj C h (mem_flags.1 m1) hn m2
        simpa using this
      refine this.trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ Fn.le
      exact_mod_cast card_le_three
    · push Not at hn
      simp only
      rw [sum_eq_zero fun f hf => indicator_of_notMem (hn f hf) _]
      positivity
  rw [integral_const_mul, Fv] at h2
  have h3 := h1.trans h2
  have : 4 * R * ∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ ≤ 4 * R * (24 * π * R ^ 2) := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

end

end CirclePacking.Sphere
