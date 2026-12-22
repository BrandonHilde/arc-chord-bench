import CirclePacking.TurningTilt
import CirclePacking.TurningAngles

/-!
# One direction, all its parallel lines

Fix a direction `α`. The line at offset `t` consists of the points `z` with `pr α z = t`. It leaves a disk of radius
`ρ` at a place where the wall has the direction `α + π/2 + arccos (t/ρ)`; this is the reference direction of the line.
Where the line crosses the side `x → y`, compare the direction of the side with the reference direction. `Psi` adds
the misalignment up over all offsets, with a sign for the sense of the crossing, so `Psi x y + Psi y x = 0`, and a sum
over all good triangles reduces to the leaves.

* `tri_bound`: for one triangle, the three terms add up to at most the misalignment of the angles crossed. Since the
  reference direction is the same all along a line, there is no error term.
-/

namespace CirclePacking.Turning

open Real intervalIntegral

/-- Offset of `z` in the direction `α`. -/
noncomputable def pr (α : ℝ) (z : ℂ) : ℝ := z.re * cos α + z.im * sin α

lemma pr_sub (α : ℝ) (x y : ℂ) : pr α (y - x) = pr α y - pr α x := by
  simp only [pr, Complex.sub_re, Complex.sub_im]; ring

lemma pr_eq (α : ℝ) (z : ℂ) : pr α z = ‖z‖ * cos (Complex.arg z - α) := by
  rw [pr, cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  linear_combination (-cos α) * h1 - sin α * h2

/-! ### Sides -/

/-- Misalignment of the side `x y` with the reference direction of the line at offset `t`. -/
noncomputable def H (α ρ : ℝ) (x y : ℂ) (t : ℝ) : ℝ :=
  d6 (Complex.arg (y - x) + (-α - π / 2 - arccos (t / ρ)))

lemma H_cont (α ρ : ℝ) (x y : ℂ) : Continuous (H α ρ x y) := by
  unfold H
  exact d6_cont.comp (continuous_const.add (continuous_const.sub (continuous_arccos.comp (by fun_prop))))

/-- Signed sum of the misalignment over all lines crossing the side. -/
noncomputable def Psi (α ρ : ℝ) (x y : ℂ) : ℝ := ∫ t in (pr α x)..(pr α y), H α ρ x y t

lemma d6_congr {a b : ℝ} (h : (a : Real.Angle) = b) (c : ℝ) : d6 (a + c) = d6 (b + c) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a + c = b + c + ((6 * k : ℤ) : ℝ) * (π / 3) by push_cast; linarith, d6_shift]

lemma d6_congr_pi {a b : ℝ} (h : (a : Real.Angle) = b + (π : ℝ)) (c : ℝ) : d6 (a + c) = d6 (b + c) := by
  rw [← Real.Angle.coe_add] at h
  rw [d6_congr h, show b + π + c = b + c + ((3 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift]

lemma Psi_swap {α ρ : ℝ} {x y : ℂ} (h : x ≠ y) : Psi α ρ x y + Psi α ρ y x = 0 := by
  have h2 : ((Complex.arg (y - x) : ℝ) : Real.Angle) = (Complex.arg (x - y) : ℝ) + (π : ℝ) := by
    rw [← neg_sub x y]; exact Complex.arg_neg_coe_angle (sub_ne_zero.2 h)
  have e : H α ρ x y = H α ρ y x := funext fun t => d6_congr_pi h2 _
  rw [Psi, Psi, e, integral_symm (pr α x) (pr α y)]; ring

/-- Two sides at a corner differ in direction by the angle there. -/
lemma corner {p u v : ℂ} (hu : u ≠ p) (hv : v ≠ p) (k : ℝ) :
    |d6 (Complex.arg (u - p) + k) - d6 (Complex.arg (p - v) + k)| ≤ d6 (ang p u v) := by
  have hu' := sub_ne_zero.2 hu
  have hv' := sub_ne_zero.2 hv
  have h1 : ((Complex.arg (p - v) : ℝ) : Real.Angle) = (Complex.arg (v - p) : ℝ) + (π : ℝ) := by
    rw [← neg_sub v p]; exact Complex.arg_neg_coe_angle hv'
  have h2 : ((Complex.arg (v - p) : ℝ) : Real.Angle) = ((Complex.arg (u - p) + ang p u v : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, ang, Complex.arg_mul_coe_angle hv' ((map_ne_zero (starRingEnd ℂ)).2 hu'),
      Complex.arg_conj_coe_angle]
    abel
  rw [d6_congr_pi h1, d6_congr h2]
  have h3 := d6_add (Complex.arg (u - p) + k) (ang p u v)
  have h4 := d6_add (Complex.arg (u - p) + ang p u v + k) (-ang p u v)
  rw [d6_neg, show Complex.arg (u - p) + ang p u v + k + -ang p u v = Complex.arg (u - p) + k by ring] at h4
  rw [show Complex.arg (u - p) + k + ang p u v = Complex.arg (u - p) + ang p u v + k by ring] at h3
  rw [abs_le]; constructor <;> linarith

/-- A line that crosses a triangle meets two sides. Here `b` lies between `a` and `c`. -/
lemma three_mid {g1 g2 g3 : ℝ → ℝ} (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3)
    {a b c D1 D3 : ℝ} (hb : b ∈ Set.uIcc a c)
    (h1 : ∀ t ∈ Set.uIcc a b, t ∈ Set.uIcc c a → |g1 t - g3 t| ≤ D1)
    (h3 : ∀ t ∈ Set.uIcc c a, t ∈ Set.uIcc b c → |g3 t - g2 t| ≤ D3) :
    (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) ≤ D1 * |b - a| + D3 * |c - b| := by
  have I : ∀ (g : ℝ → ℝ) (u v : ℝ), Continuous g → IntervalIntegrable g MeasureTheory.volume u v :=
    fun g u v h => h.intervalIntegrable u v
  have e : (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) =
      (∫ t in a..b, (g1 t - g3 t)) + ∫ t in b..c, (g2 t - g3 t) := by
    rw [integral_sub (I _ _ _ c1) (I _ _ _ c3), integral_sub (I _ _ _ c2) (I _ _ _ c3), integral_symm a c,
      ← integral_add_adjacent_intervals (I g3 a b c3) (I g3 b c c3)]
    ring
  have s1 : Set.uIcc a b ⊆ Set.uIcc c a := by
    rw [Set.uIcc_comm c a]; exact Set.uIcc_subset_uIcc_left hb
  have s2 : Set.uIcc b c ⊆ Set.uIcc c a := by
    rw [Set.uIcc_comm c a]; exact Set.uIcc_subset_uIcc_right hb
  have b1 := norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun t => g1 t - g3 t) (C := D1)
    fun t ht => h1 t (Set.uIoc_subset_uIcc ht) (s1 (Set.uIoc_subset_uIcc ht))
  have b2 := norm_integral_le_of_norm_le_const (a := b) (b := c) (f := fun t => g2 t - g3 t) (C := D3)
    fun t ht => by
      rw [norm_eq_abs, abs_sub_comm]
      exact h3 t (s2 (Set.uIoc_subset_uIcc ht)) (Set.uIoc_subset_uIcc ht)
  rw [e]
  exact add_le_add ((le_abs_self _).trans b1) ((le_abs_self _).trans b2)

lemma three {g1 g2 g3 : ℝ → ℝ} (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3)
    {a b c D1 D2 D3 : ℝ}
    (h1 : ∀ t ∈ Set.uIcc a b, t ∈ Set.uIcc c a → |g1 t - g3 t| ≤ D1)
    (h2 : ∀ t ∈ Set.uIcc b c, t ∈ Set.uIcc a b → |g2 t - g1 t| ≤ D2)
    (h3 : ∀ t ∈ Set.uIcc c a, t ∈ Set.uIcc b c → |g3 t - g2 t| ≤ D3) :
    (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) ≤
      ((|a - c| + |b - a| - |c - b|) * D1 + (|b - a| + |c - b| - |a - c|) * D2 +
        (|c - b| + |a - c| - |b - a|) * D3) / 2 := by
  have mid : b ∈ Set.uIcc a c ∨ c ∈ Set.uIcc b a ∨ a ∈ Set.uIcc c b := by
    simp only [Set.mem_uIcc]
    rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;> rcases le_total a c with h'' | h'' <;>
      tauto
  have len : ∀ u v w : ℝ, v ∈ Set.uIcc u w → |w - u| = |v - u| + |w - v| := by
    intro u v w h
    rcases Set.mem_uIcc.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  rcases mid with h | h | h
  · have := three_mid c1 c2 c3 h h1 h3
    have e := len a b c h
    rw [abs_sub_comm c a] at e
    rw [e]; linarith
  · have := three_mid c2 c3 c1 h h2 h1
    have e := len b c a h
    rw [abs_sub_comm a b] at e
    rw [e]; linarith
  · have := three_mid c3 c1 c2 h h3 h2
    have e := len c a b h
    rw [abs_sub_comm b c] at e
    rw [e]; linarith

/-- The corners of a triangle seen in the direction `α`. -/
noncomputable def cornersAt (α : ℝ) (x y w : ℂ) : ℝ :=
  (|pr α (x - w)| + |pr α (y - x)| - |pr α (w - y)|) * d6 (ang x y w) +
  (|pr α (y - x)| + |pr α (w - y)| - |pr α (x - w)|) * d6 (ang y w x) +
  (|pr α (w - y)| + |pr α (x - w)| - |pr α (y - x)|) * d6 (ang w x y)

/-- The three terms of a triangle. -/
theorem tri_bound (α ρ : ℝ) {x y w : ℂ} (h1 : y ≠ x) (h2 : w ≠ y) (h3 : x ≠ w) :
    Psi α ρ x y + Psi α ρ y w + Psi α ρ w x ≤ cornersAt α x y w / 2 := by
  have := three (a := pr α x) (b := pr α y) (c := pr α w) (H_cont α ρ x y) (H_cont α ρ y w) (H_cont α ρ w x) (fun t _ _ => corner h1 h3.symm _)
    (fun t _ _ => corner h2 h1.symm _) (fun t _ _ => corner h3 h2.symm _)
  unfold Psi cornersAt
  rw [pr_sub, pr_sub, pr_sub]
  refine this.trans (le_of_eq ?_)
  ring

end CirclePacking.Turning
