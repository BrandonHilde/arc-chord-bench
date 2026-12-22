import CirclePacking.SphereAverage

/-!
# The mean of the turning inequality

`total_cost`: the turning inequality for the points inside a circle, averaged over all circles of one size, bounds the
total misalignment of the faces from below.
-/

namespace CirclePacking.Sphere

open Real MeasureTheory Finset Turning

noncomputable section

variable {X : Finset E} {R : ℝ}

/-- `1` if the circle around `m` separates `x` and `y`, else `0`. -/
def D (R c : ℝ) (x y m : E) : ℝ :=
  (capOf R c x \ capOf R c y).indicator (fun _ => (1 : ℝ)) m + (capOf R c y \ capOf R c x).indicator (fun _ => (1 : ℝ)) m

lemma D_comm (R c : ℝ) (x y m : E) : D R c x y m = D R c y x m := by unfold D; ring

open Classical in
lemma D_eq (R c : ℝ) (x y m : E) : D R c x y m = if (m ∈ capOf R c x ↔ m ∈ capOf R c y) then 0 else 1 := by
  unfold D
  simp only [Set.indicator, Set.mem_sdiff]
  by_cases h1 : m ∈ capOf R c x <;> by_cases h2 : m ∈ capOf R c y <;> simp [h1, h2]

lemma D_int (R c : ℝ) (x y : E) : Integrable (D R c x y) ∧ ∫ m, D R c x y m = sepOf R c x y := by
  have h1 := ind_int ((capOf_meas R c x).diff (capOf_meas R c y)) (ball_fin fun _ hn => hn.1.1)
  have h2 := ind_int ((capOf_meas R c y).diff (capOf_meas R c x)) (ball_fin fun _ hn => hn.1.1)
  refine ⟨h1.1.add h2.1, ?_⟩
  unfold D
  rw [integral_add h1.1 h2.1, h1.2, h2.2]; rfl

lemma d6_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 6) : d6 x = x := by
  have hp := pi_pos
  rw [d6_of_abs (by rw [abs_of_nonneg h0]; linarith), abs_of_nonneg h0, min_eq_left (by linarith)]

/-- The turning inequality for one circle. -/
lemma turn_at (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hρ : ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12)) (m : E) :
    ∑ v ∈ X, curv X v * (capOf R (cos ρ) v).indicator (fun _ => (1 : ℝ)) m ≤
      ∑ f ∈ flags X, d6 (ang f.1 f.2.1 f.2.2) *
        (1 / 2 * (D R (cos ρ) f.1 f.2.1 m + D R (cos ρ) f.1 f.2.2 m - D R (cos ρ) f.2.1 f.2.2 m)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = cos ρ := ⟨_, rfl⟩
  by_cases hm : ‖m‖ < 1
  swap
  · have z : ∀ x, m ∉ capOf R (cos ρ) x := fun x h => hm h.1
    rw [sum_eq_zero fun v _ => by rw [Set.indicator_of_notMem (z v), mul_zero], sum_eq_zero fun f _ => by
      rw [D_eq, D_eq, D_eq]; simp [z]]
  have memS : ∀ x ∈ X, (x ∈ inside X R (cos ρ) m ↔ m ∈ capOf R (cos ρ) x) := fun x hx => by
    rw [mem_inside]; exact ⟨fun h => ⟨hm, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  have e1 : ∑ v ∈ X, curv X v * (capOf R (cos ρ) v).indicator (fun _ => (1 : ℝ)) m =
      ∑ v ∈ inside X R (cos ρ) m, curv X v := by
    unfold inside
    rw [sum_filter]
    refine sum_congr rfl fun v hv => ?_
    by_cases h : cos ρ * ‖m‖ * R < dot m v
    · rw [if_pos h, Set.indicator_of_mem (show m ∈ capOf R (cos ρ) v from ⟨hm, h⟩), mul_one]
    · rw [if_neg h, Set.indicator_of_notMem (fun hh => h hh.2), mul_zero]
  have n0 : 0 ≤ ∑ v ∈ inside X R (cos ρ) m, curv X v :=
    sum_nonneg fun v hv => curv_nonneg C (mem_inside.1 hv).1
  have n1 : ∑ v ∈ inside X R (cos ρ) m, curv X v ≤ π / 6 := by
    by_cases h0 : m = 0
    · have : inside X R (cos ρ) m = ∅ := by
        ext x; simp [mem_inside, h0, dot]
      rw [this, sum_empty]; positivity
    · exact curv_inside C hR sat ρ0 hρ h0
  rw [e1, ← d6_small n0 n1]
  refine (turning (X := X) _).trans (sum_le_sum ?_)
  rintro ⟨x, y, w⟩ hf
  have h := mem_flags.1 hf
  have a1 := memS x h.hx
  have a2 := memS y h.hy
  have a3 := memS w h.hw
  simp only [Lone, a1, a2, a3, D_eq]
  by_cases h1 : m ∈ capOf R (cos ρ) x <;> by_cases h2 : m ∈ capOf R (cos ρ) y <;>
    by_cases h3 : m ∈ capOf R (cos ρ) w <;> simp [h1, h2, h3] <;> linarith

/-- The average of the turning inequality. -/
lemma average (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) {ρ : ℝ} (ρ0 : 0 < ρ)
    (hρ : ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12)) :
    8 * π ^ 2 / 3 * (1 - cos ρ) ≤ ∑ f ∈ flags X, d6 (ang f.1 f.2.1 f.2.2) *
        (1 / 2 * (sepOf R (cos ρ) f.1 f.2.1 + sepOf R (cos ρ) f.1 f.2.2 - sepOf R (cos ρ) f.2.1 f.2.2)) := by
  have hp := pi_pos
  have a1 : arccos (11 / 12) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  have e0 := arccos_nonneg (1 - 2 / R ^ 2)
  have c0 : 0 ≤ cos ρ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have c1 : cos ρ < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ρ0
  have ci := fun v => ind_int (capOf_meas R (cos ρ) v) (capOf_fin R (cos ρ) v)
  have di := fun x y => D_int R (cos ρ) x y
  have i1 : ∀ v ∈ X, Integrable fun m => curv X v * (capOf R (cos ρ) v).indicator (fun _ => (1 : ℝ)) m :=
    fun v _ => (ci v).1.const_mul _
  have i0 : ∀ x y w : E, Integrable fun m => D R (cos ρ) x y m + D R (cos ρ) x w m - D R (cos ρ) y w m :=
    fun x y w => ((di x y).1.add (di x w).1).sub (di y w).1
  have i2 : ∀ f ∈ flags X, Integrable fun m => d6 (ang f.1 f.2.1 f.2.2) *
      (1 / 2 * (D R (cos ρ) f.1 f.2.1 m + D R (cos ρ) f.1 f.2.2 m - D R (cos ρ) f.2.1 f.2.2 m)) :=
    fun f _ => ((i0 f.1 f.2.1 f.2.2).const_mul _).const_mul _
  have h := integral_mono (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)
    (fun m => turn_at C hR sat ρ0.le hρ m)
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2] at h
  have l : ∑ v ∈ X, ∫ m, curv X v * (capOf R (cos ρ) v).indicator (fun _ => (1 : ℝ)) m = 8 * π ^ 2 / 3 * (1 - cos ρ) := by
    have : ∀ v ∈ X, ∫ m, curv X v * (capOf R (cos ρ) v).indicator (fun _ => (1 : ℝ)) m =
        curv X v * (2 * π / 3 * (1 - cos ρ)) := by
      intro v hv
      rw [integral_const_mul, (ci v).2, capOf_vol C c0 c1 hv]
    rw [sum_congr rfl this, ← sum_mul, curv_total C]; ring
  rw [l] at h
  refine h.trans (le_of_eq (sum_congr rfl fun f _ => ?_))
  have i5 : Integrable fun m => D R (cos ρ) f.1 f.2.1 m + D R (cos ρ) f.1 f.2.2 m := (di _ _).1.add (di _ _).1
  rw [integral_const_mul, integral_const_mul, integral_sub i5 (di _ _).1,
    integral_add (di _ _).1 (di _ _).1, (di _ _).2, (di _ _).2, (di _ _).2]

/-- **The total misalignment.** `β` bounds the angle between neighbours by their distance. -/
theorem total_cost (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) {ρ : ℝ} (ρ0 : 0 < ρ)
    (hρ : ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12)) {β : ℝ}
    (hβ : ∀ x y w, Face X x y w → InnerProductGeometry.angle y w ≤ β * ‖w - y‖) :
    4 * π ^ 2 * (1 - cos ρ) ≤ sin ρ * β *
      ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) := by
  have hp := pi_pos
  have a1 : arccos (11 / 12) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  have e0 := arccos_nonneg (1 - 2 / R ^ 2)
  have c0 : 0 ≤ cos ρ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have s0 : 0 < sin ρ := sin_pos_of_pos_of_lt_pi ρ0 (by linarith)
  have h := average C hR sat ρ0 hρ
  obtain ⟨S, hS⟩ : ∃ S : E → E → ℝ, S = fun x y => sepOf R (cos ρ) x y := ⟨_, rfl⟩
  have Sc : ∀ x y, S x y = S y x := by intro x y; rw [hS]; exact sepOf_comm _ _ _ _
  obtain ⟨d, hd⟩ : ∃ d : E → E → E → ℝ, d = fun x y w => d6 (ang x y w) := ⟨_, rfl⟩
  -- put the sides first
  have r1 : ∑ f ∈ flags X, d6 (ang f.1 f.2.1 f.2.2) *
        (1 / 2 * (sepOf R (cos ρ) f.1 f.2.1 + sepOf R (cos ρ) f.1 f.2.2 - sepOf R (cos ρ) f.2.1 f.2.2)) =
      ∑ f ∈ flags X, 1 / 2 * (S f.2.1 f.2.2 * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2)) := by
    have b1 := sum_rot (X := X) fun x y w => S x w * d x y w
    have b2 := sum_rot (X := X) fun x y w => S x y * d x y w
    have b3 := sum_rot (X := X) fun x y w => S y x * d y w x
    have l : ∑ f ∈ flags X, d6 (ang f.1 f.2.1 f.2.2) *
        (1 / 2 * (sepOf R (cos ρ) f.1 f.2.1 + sepOf R (cos ρ) f.1 f.2.2 - sepOf R (cos ρ) f.2.1 f.2.2)) =
        1 / 2 * (∑ f ∈ flags X, S f.1 f.2.1 * d f.1 f.2.1 f.2.2 + ∑ f ∈ flags X, S f.1 f.2.2 * d f.1 f.2.1 f.2.2 -
          ∑ f ∈ flags X, S f.2.1 f.2.2 * d f.1 f.2.1 f.2.2) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum, hS, hd]
      exact sum_congr rfl fun f _ => by ring
    have r : ∑ f ∈ flags X, 1 / 2 * (S f.2.1 f.2.2 * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2)) =
        1 / 2 * (∑ f ∈ flags X, S f.2.1 f.2.2 * d f.2.1 f.2.2 f.1 + ∑ f ∈ flags X, S f.2.2 f.2.1 * d f.2.2 f.1 f.2.1 -
          ∑ f ∈ flags X, S f.2.1 f.2.2 * d f.1 f.2.1 f.2.2) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun f _ => by rw [Sc f.2.2 f.2.1]; ring
    have b4 := sum_rot (X := X) fun x y w => S y w * d y w x
    have b5 := sum_rot (X := X) fun x y w => S w y * d w x y
    rw [l, r]
    linarith
  rw [r1] at h
  have r2 : ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) =
      ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2) := by
    have b1 := sum_rot (X := X) fun x y w => ‖y - x‖ * d x y w
    have b2 := sum_rot (X := X) fun x y w => ‖x - w‖ * d x y w
    have b3 := sum_rot (X := X) fun x y w => ‖x - w‖ * d w x y
    have b4 := sum_rot (X := X) fun x y w => ‖w - y‖ * d w x y
    have l : ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) =
        ∑ f ∈ flags X, ‖f.1 - f.2.2‖ * d f.1 f.2.1 f.2.2 + ∑ f ∈ flags X, ‖f.2.1 - f.1‖ * d f.1 f.2.1 f.2.2 -
          ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * d f.1 f.2.1 f.2.2 := by
      rw [← sum_add_distrib, ← sum_sub_distrib, hd]
      exact sum_congr rfl fun f _ => by ring
    have r : ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2) =
        ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * d f.2.1 f.2.2 f.1 + ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * d f.2.2 f.1 f.2.1 -
          ∑ f ∈ flags X, ‖f.2.2 - f.2.1‖ * d f.1 f.2.1 f.2.2 := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun f _ => by ring
    rw [l, r]
    linarith
  rw [r2, mul_sum]
  have key : ∑ f ∈ flags X, 1 / 2 * (S f.2.1 f.2.2 * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2)) ≤
      ∑ f ∈ flags X, 2 / 3 * (sin ρ * β *
        (‖f.2.2 - f.2.1‖ * (d f.2.1 f.2.2 f.1 + d f.2.2 f.1 f.2.1 - d f.1 f.2.1 f.2.2))) := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf
    have hF := mem_flags.1 hf
    have h1 := sep_le C c0 s0 (cos_sq_add_sin_sq ρ) hF.hy hF.hw
    have h2 := mul_le_mul_of_nonneg_left (hβ x y w hF) (by positivity : 0 ≤ 4 * sin ρ / 3)
    have h3 : 0 ≤ d y w x + d w x y - d x y w := by
      have e : d6 (ang x y w) = d6 (ang y w x + ang w x y) := by
        rw [show ang x y w = -(ang y w x + ang w x y) + ((3 : ℤ) : ℝ) * (π / 3) by
          have := ang_sum hF; push_cast; linarith, d6_shift, d6_neg]
      have := d6_add (ang y w x) (ang w x y)
      rw [hd]; simp only; rw [e]; linarith
    have h4 : S y w ≤ 4 * sin ρ / 3 * (β * ‖w - y‖) := by rw [hS]; exact h1.trans h2
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    simp only
    linarith
  have := h.trans key
  rw [← mul_sum] at this
  linarith

end

end CirclePacking.Sphere
