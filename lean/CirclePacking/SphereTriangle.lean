import CirclePacking.SphereAverage
import CirclePacking.TurningTriangle

/-!
# The faces as triangles

If every point of the sphere is closer than 2 to a point of `X`, then the circle around each face has radius less than 2.

* `Face.price`: the interior lemma for a face;
* `transfer`: what is passed across long sides is paid on the other side;
* `cost_le`: the total misalignment is at most `π K` times (total area minus `√3` for each face).
-/

namespace CirclePacking.Sphere

open Real Finset Turning

noncomputable section

variable {X : Finset E} {R : ℝ} {x y w : E}

/-- The normal vector of a face; its length is twice the area. -/
def nor (x y w : E) : E := cr (y - x) (w - x)

lemma nor_rot (x y w : E) : nor y w x = nor x y w := by
  ext i; fin_cases i <;> simp [nor, cr] <;> ring

lemma nor_pos (C : Conf X R) (h : Face X x y w) : 0 < ‖nor x y w‖ := norm_pos_iff.2 (cr_ne C h)

/-- The height of the plane of a face. -/
lemma height (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) (h : Face X x y w) :
    (R - 2 / R) * ‖nor x y w‖ < det x y w := by
  have R0 := C.R0
  obtain ⟨N, hN⟩ : ∃ N, N = nor x y w := ⟨_, rfl⟩
  have N0 : 0 < ‖N‖ := by rw [hN]; exact nor_pos C h
  obtain ⟨z, hz, h1⟩ := sat ((R / ‖N‖) • N) (by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg R0.le, div_mul_cancel₀ _ N0.ne'])
  have h2 : dot N z ≤ det x y w := by
    have := h.below' hz
    rw [above_eq, cr_dot_first] at this
    rw [hN]; unfold nor; linarith
  have h3 : ‖z - (R / ‖N‖) • N‖ ^ 2 = 2 * R ^ 2 - 2 * (R / ‖N‖) * dot N z := by
    rw [norm_sub_sq_real, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg R0.le, div_mul_cancel₀ _ N0.ne', C.norm hz,
      real_inner_smul_right, inner_eq, dot_comm]
    ring
  have h4 : ‖z - (R / ‖N‖) • N‖ ^ 2 < 4 := by nlinarith [norm_nonneg (z - (R / ‖N‖) • N)]
  rw [h3] at h4
  have h5 : R ^ 2 - 2 < R / ‖N‖ * dot N z := by linarith
  have h6 := mul_lt_mul_of_pos_right h5 (by positivity : 0 < ‖N‖ / R)
  have e1 : R / ‖N‖ * dot N z * (‖N‖ / R) = dot N z := by field_simp
  have e2 : (R ^ 2 - 2) * (‖N‖ / R) = (R - 2 / R) * ‖N‖ := by field_simp
  rw [e1, e2] at h6
  rw [← hN]; exact h6.trans_le h2

lemma sin_ang (x y w : E) : sin (ang x y w) * (‖y - x‖ * ‖x - w‖) = ‖nor x y w‖ := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (y - x) (w - x)
  rw [norm_sub_rev w x] at h
  unfold ang
  rw [h, ← sqrt_sq (norm_nonneg (nor x y w)), norm_sq]
  congr 1
  simp only [inner_eq]
  simp [nor, cr, dot]; ring

/-- The product of the sides, the area and the height of the plane. -/
lemma circum (C : Conf X R) (h : Face X x y w) :
    (‖w - y‖ * ‖x - w‖ * ‖y - x‖) ^ 2 = 4 * (‖nor x y w‖ ^ 2 * R ^ 2 - det x y w ^ 2) := by
  have e1 : 2 * dot x (y - x) = -dot (y - x) (y - x) := by
    have h1 := C.round x h.hx
    have h2 := C.round y h.hy
    have : dot y y = dot x x + 2 * dot x (y - x) + dot (y - x) (y - x) := by simp [dot]; ring
    linarith
  have e2 : 2 * dot x (w - x) = -dot (w - x) (w - x) := by
    have h1 := C.round x h.hx
    have h2 := C.round w h.hw
    have : dot w w = dot x x + 2 * dot x (w - x) + dot (w - x) (w - x) := by simp [dot]; ring
    linarith
  have e3 : dot (nor x y w) (nor x y w) * dot x x - det x y w ^ 2 = dot x (w - x) ^ 2 * dot (y - x) (y - x) -
      2 * dot x (y - x) * dot x (w - x) * dot (y - x) (w - x) + dot x (y - x) ^ 2 * dot (w - x) (w - x) := by
    simp [nor, cr, det, dot]; ring
  have e5 : dot (w - y) (w - y) = dot (y - x) (y - x) - 2 * dot (y - x) (w - x) + dot (w - x) (w - x) := by
    simp [dot]; ring
  have e6 : dot (x - w) (x - w) = dot (w - x) (w - x) := by simp [dot]; ring
  have e7 : dot x (y - x) = -dot (y - x) (y - x) / 2 := by linarith
  have e8 : dot x (w - x) = -dot (w - x) (w - x) / 2 := by linarith
  rw [mul_pow, mul_pow, norm_sq, norm_sq, norm_sq, norm_sq, ← C.round x h.hx, e3, e5, e6, e7, e8]; ring

/-- The law of sines, with the diameter `D < 4` of the circle around a face. -/
lemma Face.sines (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) (h : Face X x y w) :
    ∃ D : ℝ, 0 < D ∧ D < 4 ∧ ‖w - y‖ = D * sin (ang x y w) ∧
    ‖x - w‖ = D * sin (ang y w x) ∧ ‖y - x‖ = D * sin (ang w x y) ∧
    D ^ 2 * (sin (ang x y w) * sin (ang y w x) * sin (ang w x y)) = ‖nor x y w‖ := by
  have R0 := C.R0
  have S0 := nor_pos C h
  have a0 : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h.yw.symm)
  have b0 : 0 < ‖x - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h.xw)
  have c0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h.xy.symm)
  have s1 := sin_ang x y w
  have s2 := sin_ang y w x
  have s3 := sin_ang w x y
  rw [nor_rot] at s2
  rw [← nor_rot w x y] at s3
  have hh := height C hR sat h
  obtain ⟨S, hS⟩ : ∃ S, S = ‖nor x y w‖ := ⟨_, rfl⟩
  have h4 : (‖w - y‖ * ‖x - w‖ * ‖y - x‖) ^ 2 < (4 * S) ^ 2 := by
    have e4 := circum C h
    rw [← hS] at e4
    rw [← hS] at hh S0
    have r1 : 0 < R - 2 / R := by
      have : 2 / R < 1 := by rw [div_lt_one R0]; exact hR
      linarith
    have r2 : (R - 2 / R) ^ 2 * S ^ 2 < det x y w ^ 2 := by
      rw [← mul_pow]; exact pow_lt_pow_left₀ hh (by positivity) two_ne_zero
    have r3 : (R - 2 / R) ^ 2 = R ^ 2 - 4 + 4 / R ^ 2 := by field_simp; ring
    have r4 : 0 < 4 / R ^ 2 * S ^ 2 := by positivity
    rw [r3] at r2
    rw [e4]; nlinarith
  have h5 := lt_of_pow_lt_pow_left₀ 2 (by rw [hS]; positivity) h4
  rw [← hS] at S0 s1 s2 s3 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = ‖w - y‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖x - w‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ‖y - x‖ := ⟨_, rfl⟩
  rw [← hb, ← hc] at s1
  rw [← ha, norm_sub_rev y x, norm_sub_rev x y, ← hc] at s2
  rw [← ha, ← hb, ← hc] at h5 ⊢
  rw [norm_sub_rev w y, norm_sub_rev y w, ← ha, ← hb] at s3
  rw [← ha] at a0
  rw [← hb] at b0
  rw [← hc] at c0
  have t1 : sin (ang x y w) = S / (c * b) := by rw [eq_div_iff (by positivity)]; exact s1
  have t2 : sin (ang y w x) = S / (a * c) := by rw [eq_div_iff (by positivity)]; exact s2
  have t3 : sin (ang w x y) = S / (b * a) := by rw [eq_div_iff (by positivity)]; exact s3
  refine ⟨a * b * c / S, by positivity, by rw [div_lt_iff₀ S0]; exact h5, ?_, ?_, ?_, ?_⟩
  · rw [t1]; field_simp
  · rw [t2]; field_simp
  · rw [t3]; field_simp
  · rw [t1, t2, t3]; field_simp

lemma Face.angle_ge (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) (h : Face X x y w) : π / 6 ≤ ang x y w := by
  obtain ⟨D, D0, D4, h1, _⟩ := h.sines C hR sat
  have h2 := sep w h.hw y h.hy h.yw.symm
  have h3 := ang_nonneg x y w
  by_contra hh
  push Not at hh
  have h4 : sin (ang x y w) < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hh
  rw [h1] at h2
  have h5 : 0 ≤ sin (ang x y w) := sin_nonneg_of_nonneg_of_le_pi h3 (InnerProductGeometry.angle_le_pi _ _)
  nlinarith

/-- The interior lemma for a face. -/
theorem Face.price (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) (h : Face X x y w) :
    corners (ang x y w) (ang y w x) (ang w x y) ‖w - y‖ ‖x - w‖ ‖y - x‖ ≤
      π * K * (‖nor x y w‖ / 2 - √3 + pass (ang x y w) ‖w - y‖ + pass (ang y w x) ‖x - w‖ +
        pass (ang w x y) ‖y - x‖) := by
  obtain ⟨D, D0, D4, h1, h2, h3, h4⟩ := h.sines C hR sat
  have T : Tr (ang x y w) (ang y w x) (ang w x y) ‖w - y‖ ‖x - w‖ ‖y - x‖ D := by
    refine ⟨ang_sum h, h.angle_ge C hR sat sep, h.rot.angle_ge C hR sat sep, h.rot.rot.angle_ge C hR sat sep,
      sep w h.hw y h.hy h.yw.symm, sep x h.hx w h.hw h.xw, sep y h.hy x h.hx h.xy.symm, h1, h2, h3, ?_, ?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub w x y
      rw [norm_sub_rev w x, norm_sub_rev x y] at this; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub x y w
      rw [norm_sub_rev x y, norm_sub_rev y w] at this; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub y w x
      rw [norm_sub_rev y w, norm_sub_rev w x] at this; linarith
  have := interior_sym T
  rwa [pays, h4] at this

lemma ang_obtuse (h : Face X x y w) : π / 2 < ang x y w ↔ dot (y - x) (w - x) < 0 := by
  have hp := pi_pos
  have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (y - x) (w - x)
  have n1 : 0 < ‖y - x‖ * ‖w - x‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 h.xy.symm)) (norm_pos_iff.2 (sub_ne_zero.2 h.xw.symm))
  rw [inner_eq] at h1
  rw [← h1]
  unfold ang
  constructor
  · intro h2
    exact mul_neg_of_neg_of_pos (cos_neg_of_pi_div_two_lt_of_lt h2
      (by linarith [InnerProductGeometry.angle_le_pi (y - x) (w - x)])) n1
  · intro h2
    by_contra hh
    push Not at hh
    have := cos_nonneg_of_mem_Icc ⟨by linarith [InnerProductGeometry.angle_nonneg (y - x) (w - x)], hh⟩
    exact absurd h2 (not_lt.2 (mul_nonneg this n1.le))

/-- The two orientations of a triangle are not both faces. -/
lemma Face.no_flip (C : Conf X R) (h : Face X x y w) (h' : Face X w y x) : False := by
  obtain ⟨z, hz, h1, h2, h3⟩ := h.other C
  have a := h.below z hz h1 h2 h3
  have b := h'.below z hz h3 h2 h1
  have e : above w y x z = -above x y w z := by simp [above, det]; ring
  linarith

lemma t_nonneg' (l : ℝ) : 0 ≤ t l := le_min (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))

/-- What is passed across a long side is paid by the face on the other side. -/
theorem transfer (C : Conf X R) : ∑ f ∈ flags X, pass (ang f.1 f.2.1 f.2.2) ‖f.2.2 - f.2.1‖ ≤ 0 := by
  classical
  -- the face on the other side of the side opposite to the first corner
  have ex : ∀ f : E × E × E, ∃ x', Face X f.1 f.2.1 f.2.2 → Face X f.2.2 f.2.1 x' := fun f => by
    by_cases h : Face X f.1 f.2.1 f.2.2
    · obtain ⟨x', hx'⟩ := h.across C; exact ⟨x', fun _ => hx'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose o ho using ex
  obtain ⟨φ, hφ⟩ : ∃ φ : E × E × E → E × E × E, φ = fun f => (o f, f.2.2, f.2.1) := ⟨_, rfl⟩
  have mem : ∀ f ∈ flags X, φ f ∈ flags X := by
    rintro ⟨x, y, w⟩ hf
    rw [hφ]; exact mem_flags.2 (ho _ (mem_flags.1 hf)).rot.rot
  have inv : ∀ f ∈ flags X, φ (φ f) = f := by
    rintro ⟨x, y, w⟩ hf
    have h := mem_flags.1 hf
    have h1 := ho _ (mem_flags.1 (mem _ hf))
    rw [hφ] at h1 ⊢
    simp only at h1 ⊢
    rw [Face.third h.rot h1]
  have e : ∑ f ∈ flags X, pass (ang f.1 f.2.1 f.2.2) ‖f.2.2 - f.2.1‖ =
      ∑ f ∈ flags X, pass (ang (φ f).1 (φ f).2.1 (φ f).2.2) ‖(φ f).2.2 - (φ f).2.1‖ :=
    sum_bij' (fun f _ => φ f) (fun f _ => φ f) mem mem inv inv (fun f hf => by rw [inv f hf])
  have le : ∑ f ∈ flags X, (pass (ang f.1 f.2.1 f.2.2) ‖f.2.2 - f.2.1‖ +
      pass (ang (φ f).1 (φ f).2.1 (φ f).2.2) ‖(φ f).2.2 - (φ f).2.1‖) ≤ 0 := by
    refine sum_nonpos ?_
    rintro ⟨x, y, w⟩ hf
    have h := mem_flags.1 hf
    have h' := ho (x, y, w) h
    rw [hφ]
    simp only at h' ⊢
    obtain ⟨x', hx'⟩ : ∃ x', x' = o (x, y, w) := ⟨_, rfl⟩
    rw [← hx'] at h' ⊢
    have hne : x' ≠ x := by rintro rfl; exact h.no_flip C h'
    have nb := h.not_both C h' hne
    rw [← ang_obtuse h, ← ang_obtuse h'.rot.rot] at nb
    rw [norm_sub_rev y w]
    have t0 := t_nonneg' ‖w - y‖
    unfold pass
    split_ifs with a b b
    · exact absurd ⟨a, b⟩ nb
    all_goals linarith
  rw [sum_add_distrib, ← e] at le
  linarith

/-- **Total misalignment against total area.** -/
theorem cost_le (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) ≤
      π * K / 3 * (∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ / 2 - √3 * (flags X).card) := by
  have hp := pi_pos
  have K0 : 0 < K := by unfold K; positivity
  have h : ∑ f ∈ flags X, corners (ang f.1 f.2.1 f.2.2) (ang f.2.1 f.2.2 f.1) (ang f.2.2 f.1 f.2.1) ‖f.2.2 - f.2.1‖
      ‖f.1 - f.2.2‖ ‖f.2.1 - f.1‖ ≤ ∑ f ∈ flags X, π * K * (‖nor f.1 f.2.1 f.2.2‖ / 2 - √3 +
        pass (ang f.1 f.2.1 f.2.2) ‖f.2.2 - f.2.1‖ + pass (ang f.2.1 f.2.2 f.1) ‖f.1 - f.2.2‖ +
        pass (ang f.2.2 f.1 f.2.1) ‖f.2.1 - f.1‖) := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf; exact (mem_flags.1 hf).price C hR sat sep
  have t := transfer C
  have a1 := sum_rot (X := X) fun x y w => (‖x - w‖ + ‖y - x‖ - ‖w - y‖) * d6 (ang x y w)
  have a2 := sum_rot (X := X) fun x y w => (‖y - x‖ + ‖w - y‖ - ‖x - w‖) * d6 (ang y w x)
  have b1 := sum_rot (X := X) fun x y w => pass (ang x y w) ‖w - y‖
  have b2 := sum_rot (X := X) fun x y w => pass (ang y w x) ‖x - w‖
  simp only [corners] at h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  have q := mul_le_mul_of_nonneg_left t (mul_pos hp K0).le
  rw [mul_zero] at q
  rw [a2, a1, b2, b1] at h
  linarith

end

end CirclePacking.Sphere
