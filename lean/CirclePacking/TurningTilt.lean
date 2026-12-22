import CirclePacking.TurningConstant

/-!
# The function `d6`

`d6 x` is the distance from the angle `x` to the nearest multiple of 60 degrees, the misalignment of two directions of
a honeycomb. It is subadditive (`d6_add`), 1-Lipschitz (`d6_lip`) and has period 60 degrees (`d6_shift`).
-/

namespace CirclePacking.Turning

open Real

lemma d6_le (x : ℝ) (j : ℤ) : d6 x ≤ |x - j * (π / 3)| := by
  have hp : 0 < π / 3 := by positivity
  have h := mul_le_mul_of_nonneg_left (round_le (x / (π / 3)) j) hp.le
  have e : π / 3 * |x / (π / 3) - j| = |x - j * (π / 3)| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
  rw [d6]; linarith

lemma d6_eq (x : ℝ) : ∃ j : ℤ, d6 x = |x - j * (π / 3)| := by
  have hp : 0 < π / 3 := by positivity
  refine ⟨round (x / (π / 3)), ?_⟩
  rw [d6, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp

lemma d6_nonneg (x : ℝ) : 0 ≤ d6 x := by unfold d6; positivity

lemma d6_le_abs (x : ℝ) : d6 x ≤ |x| := by simpa using d6_le x 0

lemma d6_add (x y : ℝ) : d6 (x + y) ≤ d6 x + d6 y := by
  obtain ⟨i, hi⟩ := d6_eq x
  obtain ⟨j, hj⟩ := d6_eq y
  have := d6_le (x + y) (i + j)
  rw [hi, hj]
  refine this.trans ?_
  rw [show x + y - ((i + j : ℤ) : ℝ) * (π / 3) = (x - i * (π / 3)) + (y - j * (π / 3)) by push_cast; ring]
  exact abs_add_le _ _

lemma d6_shift (x : ℝ) (j : ℤ) : d6 (x + j * (π / 3)) = d6 x := by
  apply le_antisymm
  · have h := d6_add x (j * (π / 3))
    have := d6_le (j * (π / 3)) j
    rw [sub_self, abs_zero] at this
    linarith
  · have h := d6_add (x + j * (π / 3)) (-(j * (π / 3)))
    have := d6_le (-(j * (π / 3))) (-j)
    rw [show -(j * (π / 3)) - ((-j : ℤ) : ℝ) * (π / 3) = 0 by push_cast; ring, abs_zero] at this
    rw [show x + j * (π / 3) + -(j * (π / 3)) = x by ring] at h
    linarith

lemma d6_neg (x : ℝ) : d6 (-x) = d6 x := by
  have h : ∀ y, d6 (-y) ≤ d6 y := by
    intro y
    obtain ⟨j, hj⟩ := d6_eq y
    have := d6_le (-y) (-j)
    rw [hj]; refine this.trans (le_of_eq ?_)
    rw [← abs_neg]; congr 1; push_cast; ring
  apply le_antisymm (h x)
  have := h (-x); rwa [neg_neg] at this

lemma d6_lip (x y : ℝ) : |d6 x - d6 y| ≤ |x - y| := by
  have h1 := d6_add y (x - y)
  have h2 := d6_add x (y - x)
  rw [show y + (x - y) = x by ring] at h1
  rw [show x + (y - x) = y by ring] at h2
  have h3 := d6_le_abs (x - y)
  have h4 := d6_le_abs (y - x)
  rw [abs_sub_comm] at h4
  rw [abs_le]; constructor <;> linarith

lemma d6_cont : Continuous d6 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]; exact d6_lip x y).continuous

lemma d6_of_abs {x : ℝ} (h : |x| ≤ π / 3) : d6 x = min |x| (π / 3 - |x|) := by
  have hp := pi_pos
  have e : d6 x = d6 |x| := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [d6_neg]
  rw [e]
  rcases le_total |x| (π / 6) with h1 | h1
  · rw [d6_up 0 (by simp) (by simpa using h1), min_eq_left (by linarith)]; simp
  · rw [d6_down 0 (by simpa using h1) (by simpa using h), min_eq_right (by linarith)]; simp

end CirclePacking.Turning
