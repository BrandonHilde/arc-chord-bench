import CirclePacking.TurningTriangle
import CirclePacking.TurningEdge

/-!
# The turning bound for a saturated set

* `flags_ne`: there are good triangles;
* `direction`: for each direction, the turning at the leaves is at most the turning at the triangles crossed;
* `average`: the same added up over all directions;
* `Sat.bound`: a saturated set in general position in the disk of radius `b ≥ 10` has at most
  `π b² / (2√3) + (π/2) b + 1 - ε (b - 10)` points.
-/

namespace CirclePacking.Turning

open Real Finset intervalIntegral

variable {X : Finset ℂ} {b : ℝ}

theorem flags_ne (S : Sat X b) (hb : 10 ≤ b) : (flags X).Nonempty := by
  classical
  obtain ⟨x, hx, h1⟩ := S.sat 0 (by simp [nsq]; positivity)
  have hxr : nsq x < 4 := by simpa using h1
  have ex : x.re ^ 2 + x.im ^ 2 < 4 := hxr
  have ex1 : |x.re| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.im]) (by norm_num)
  obtain ⟨y', hy', h2⟩ := S.sat ⟨x.re + 2, x.im⟩ (by
    simp only [nsq]; nlinarith [(abs_le.1 ex1).2])
  have hyx' : y' ≠ x := by
    rintro rfl; simp only [nsq, Complex.sub_re, Complex.sub_im] at h2; nlinarith
  obtain ⟨y, hy, hmin⟩ := (X.erase x).exists_min_image (fun z => nsq (z - x)) ⟨y', mem_erase.2 ⟨hyx', hy'⟩⟩
  obtain ⟨hyx, hyX⟩ := mem_erase.1 hy
  have h3 : nsq (y - x) < 16 := by
    refine (hmin y' (mem_erase.2 ⟨hyx', hy'⟩)).trans_lt ?_
    simp only [nsq, Complex.sub_re, Complex.sub_im] at h2 ⊢
    have : y'.re - (x.re + 2) < 2 := by nlinarith [sq_nonneg (y'.im - x.im)]
    nlinarith
  rcases roll hx hyX hyx (s₀ := 0) (by linarith) (fun z hz => by
    rw [mul_zero, zero_mul, add_zero]
    by_cases hzx : z = x
    · rw [hzx]; simp [dt]
    · have h4 := hmin z (mem_erase.2 ⟨hzx, hz⟩)
      have e : 2 * dt (z - x) (z - y) = nsq (z - x) - nsq (y - x) + nsq (z - y) := by
        simp only [nsq, dt, Complex.sub_re, Complex.sub_im]; ring
      linarith [nsq_nonneg (z - y)]) with ⟨w, hw⟩ | ⟨c, c1, _, _, c4⟩
  · exact ⟨_, mem_flags.2 hw⟩
  · exfalso
    have n1 : ‖c‖ ≤ 4 := by
      have a1 : ‖x - c‖ = 2 := by
        rw [nsq_eq] at c1; nlinarith [norm_nonneg (x - c)]
      have a2 : ‖x‖ ≤ 2 := by rw [nsq_eq] at hxr; nlinarith [norm_nonneg x]
      have := norm_sub_le x (x - c)
      rw [sub_sub_cancel] at this; linarith
    obtain ⟨z, hz, h5⟩ := S.sat c (by rw [nsq_eq]; nlinarith [norm_nonneg c])
    linarith [c4 z hz]

/-- For each direction, the turning at the wall is at most the turning at the corners of the triangles. -/
theorem direction (b α : ℝ) (T : Star X) :
    ∑ e ∈ leaves X, Psi α b e.1 e.2 ≤ ∑ f ∈ flags X, cornersAt α f.1 f.2.1 f.2.2 / 6 := by
  have h3 : ∑ e ∈ leaves X, Psi α b e.1 e.2 = ∑ f ∈ flags X, Psi α b f.1 f.2.1 :=
    (chain T.gen (Psi α b) (fun x y a _ => by obtain ⟨w, hw⟩ := a; exact Psi_swap hw.ne.symm)).symm
  have h4 : 3 * ∑ f ∈ flags X, Psi α b f.1 f.2.1 =
      ∑ f ∈ flags X, (Psi α b f.1 f.2.1 + Psi α b f.2.1 f.2.2 + Psi α b f.2.2 f.1) := by
    have a1 := sum_rot (X := X) (fun x y _ => Psi α b x y)
    have a2 := sum_rot (X := X) (fun _ y w => Psi α b y w)
    rw [sum_add_distrib, sum_add_distrib, a2, a1]; ring
  have h5 : ∑ f ∈ flags X, (Psi α b f.1 f.2.1 + Psi α b f.2.1 f.2.2 + Psi α b f.2.2 f.1) ≤
      ∑ f ∈ flags X, 3 * (cornersAt α f.1 f.2.1 f.2.2 / 6) := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf
    have h := mem_flags.1 hf
    have := tri_bound α b h.ne h.rot.ne h.rot.rot.ne
    simp only; linarith
  rw [← mul_sum] at h5
  linarith

/-! ### All directions -/

lemma int_pr (v : ℂ) : ∫ α in (0 : ℝ)..(2 * π), |pr α v| = 4 * ‖v‖ := by
  have h1 : ∀ α ∈ Set.uIcc 0 (2 * π), |pr α v| = ‖v‖ * |sin (α + (π / 2 - Complex.arg v))| := by
    intro α _
    rw [pr_eq, abs_mul, abs_of_nonneg (norm_nonneg v), show α + (π / 2 - Complex.arg v) =
      π / 2 - (Complex.arg v - α) by ring, sin_pi_div_two_sub]
  rw [integral_congr h1, integral_const_mul, round_abs]; ring

lemma pr_cont' (v : ℂ) : Continuous fun α => |pr α v| := by unfold pr; fun_prop

theorem average (b : ℝ) (T : Star X) :
    ∑ e ∈ leaves X, ∫ α in (0 : ℝ)..(2 * π), Psi α b e.1 e.2 ≤
      2 * ∑ f ∈ flags X, corners (ang f.1 f.2.1 f.2.2) (ang f.2.1 f.2.2 f.1) (ang f.2.2 f.1 f.2.1)
        ‖f.2.2 - f.2.1‖ ‖f.1 - f.2.2‖ ‖f.2.1 - f.1‖ / 3 := by
  have cc : ∀ x y w : ℂ, Continuous fun α => cornersAt α x y w := by
    intro x y w
    have k1 := pr_cont' (x - w)
    have k2 := pr_cont' (y - x)
    have k3 := pr_cont' (w - y)
    unfold cornersAt
    exact ((((k1.add k2).sub k3).mul continuous_const).add (((k2.add k3).sub k1).mul continuous_const)).add
      (((k3.add k1).sub k2).mul continuous_const)
  have s1 : Continuous fun α => ∑ e ∈ leaves X, Psi α b e.1 e.2 := continuous_finsetSum _ fun e _ => Psi_cont b _ _
  have s2 : Continuous fun α => ∑ f ∈ flags X, cornersAt α f.1 f.2.1 f.2.2 / 6 :=
    continuous_finsetSum _ fun f _ => (cc _ _ _).div_const 6
  have h1 := integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π) (ci s1 _ _) (ci s2 _ _) (fun α _ => direction b α T)
  rw [integral_finsetSum fun e _ => ci (Psi_cont b _ _) _ _,
    integral_finsetSum fun f _ => ci ((cc _ _ _).div_const 6) _ _] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have i : ∀ v : ℂ, IntervalIntegrable (fun α => |pr α v|) MeasureTheory.volume 0 (2 * π) := fun v => ci (pr_cont' v) _ _
  have part : ∀ (u v w : ℂ) (d : ℝ), ∫ α in (0 : ℝ)..(2 * π), (|pr α u| + |pr α v| - |pr α w|) * d =
      4 * (‖u‖ + ‖v‖ - ‖w‖) * d := by
    intro u v w d
    rw [integral_mul_const, integral_sub ((i u).add (i v)) (i w), integral_add (i u) (i v), int_pr, int_pr, int_pr]
    ring
  have j : ∀ (u v w : ℂ) (d : ℝ), IntervalIntegrable (fun α => (|pr α u| + |pr α v| - |pr α w|) * d)
      MeasureTheory.volume 0 (2 * π) := fun u v w d => (((i u).add (i v)).sub (i w)).mul_const d
  rw [integral_div]
  unfold cornersAt corners
  rw [integral_add ((j _ _ _ _).add (j _ _ _ _)) (j _ _ _ _), integral_add (j _ _ _ _) (j _ _ _ _),
    part, part, part]
  ring

/-! ### The bound -/

theorem Sat.main (S : Sat X b) (hb : 10 ≤ b) :
    J * (b - 10) ≤ K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3) := by
  have hp := pi_pos
  have T := S.star hb (flags_ne S hb)
  have h1 := average b T
  -- leaves
  have h2 : ∑ e ∈ leaves X, (J * (b * ang 0 e.1 e.2) - (2 * π * K * ((b ^ 2 * ang 0 e.1 e.2 - crs e.1 e.2) / 2 +
      √3 / 2 * (b * ang 0 e.1 e.2) - √3 - t ‖e.2 - e.1‖) + 10 * J * ang 0 e.1 e.2)) ≤
      ∑ e ∈ leaves X, ∫ α in (0 : ℝ)..(2 * π), Psi α b e.1 e.2 := by
    refine sum_le_sum ?_
    rintro ⟨p, q⟩ he
    obtain ⟨c, s, L, _⟩ := witness S he
    exact L.cost hb
  -- triangles
  let g : ℂ → ℂ → ℂ → ℝ := fun x y w => pass (ang w x y) ‖y - x‖
  have h3 : ∑ f ∈ flags X, corners (ang f.1 f.2.1 f.2.2) (ang f.2.1 f.2.2 f.1) (ang f.2.2 f.1 f.2.1)
      ‖f.2.2 - f.2.1‖ ‖f.1 - f.2.2‖ ‖f.2.1 - f.1‖ / 3 ≤ π * K * ∑ f ∈ flags X,
        (crs (f.2.1 - f.1) (f.2.2 - f.1) / 6 - √3 / 3 + (g f.2.1 f.2.2 f.1 + g f.2.2 f.1 f.2.1 + g f.1 f.2.1 f.2.2) / 3) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf
    have := (mem_flags.1 hf).price S.sep
    simp only [g]; linarith
  have h4 : ∑ f ∈ flags X, (g f.2.1 f.2.2 f.1 + g f.2.2 f.1 f.2.1 + g f.1 f.2.1 f.2.2) / 3 ≤
      ∑ e ∈ leaves X, t ‖e.2 - e.1‖ := by
    have a1 := sum_rot (X := X) g
    have a2 := sum_rot (X := X) (fun x y w => g y w x)
    rw [← sum_div, sum_add_distrib, sum_add_distrib, a2, a1]
    have := transfer (X := X) T.gen
    simp only [g]; linarith
  have h5 := sum_area (X := X) T.gen
  have h6 := count T
  have h7 := turn T
  have e3 : ∑ f ∈ flags X, (crs (f.2.1 - f.1) (f.2.2 - f.1) / 6 - √3 / 3 +
      (g f.2.1 f.2.2 f.1 + g f.2.2 f.1 f.2.1 + g f.1 f.2.1 f.2.2) / 3) =
      3 * (∑ e ∈ leaves X, crs e.1 e.2) / 6 - 3 * (2 * X.card - (leaves X).card - 2) * (√3 / 3) +
        ∑ f ∈ flags X, (g f.2.1 f.2.2 f.1 + g f.2.2 f.1 f.2.1 + g f.1 f.2.1 f.2.2) / 3 := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, h6, ← h5, sum_div]
  rw [e3] at h3
  have h8 : ∑ e ∈ leaves X, (J * (b * ang 0 e.1 e.2) - (2 * π * K * ((b ^ 2 * ang 0 e.1 e.2 - crs e.1 e.2) / 2 +
      √3 / 2 * (b * ang 0 e.1 e.2) - √3 - t ‖e.2 - e.1‖) + 10 * J * ang 0 e.1 e.2)) =
      2 * π * (J * (b - 10)) - 2 * π * K * (π * b ^ 2 - (∑ e ∈ leaves X, crs e.1 e.2) / 2 + √3 * π * b -
        (leaves X).card * √3 - ∑ e ∈ leaves X, t ‖e.2 - e.1‖) := by
    have e : ∀ e ∈ leaves X, J * (b * ang 0 e.1 e.2) - (2 * π * K * ((b ^ 2 * ang 0 e.1 e.2 - crs e.1 e.2) / 2 +
        √3 / 2 * (b * ang 0 e.1 e.2) - √3 - t ‖e.2 - e.1‖) + 10 * J * ang 0 e.1 e.2) =
        (J * (b - 10) - π * K * (b ^ 2 + √3 * b)) * ang 0 e.1 e.2 + π * K * crs e.1 e.2 +
          2 * π * K * t ‖e.2 - e.1‖ + 2 * π * K * √3 := by intro e _; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h7,
      sum_const, nsmul_eq_mul]
    ring
  rw [h8] at h2
  have PK : 0 < 2 * π := by linarith
  have h9 := h2.trans h1
  have h10 : 2 * π * (J * (b - 10)) ≤ 2 * π * (K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3)) := by
    have h11 := mul_le_mul_of_nonneg_left h4 (by have := K_pos; positivity : 0 ≤ 2 * π * K)
    linarith
  exact le_of_mul_le_mul_left h10 PK

/-- The constant `ε = √3 (√3 - √2) (√2 - 1) (2 - √3) = 0.0611…`. -/
noncomputable def eps : ℝ := √3 * (√3 - √2) * (√2 - 1) * (2 - √3)

theorem Sat.bound (S : Sat X b) (hb : 10 ≤ b) :
    (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - eps * (b - 10) := by
  have h := S.main hb
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r0 : 0 < 2 * √3 := by positivity
  have hJ : J = K * (2 * √3 * eps) := by
    have := epsilon_eq
    rw [div_eq_iff (mul_pos r0 K_pos).ne'] at this
    rw [this, eps]; ring
  rw [hJ, mul_assoc] at h
  have h4 := le_of_mul_le_mul_left h K_pos
  have h5 : (X.card : ℝ) * (2 * √3) ≤ (π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - eps * (b - 10)) * (2 * √3) := by
    have e : (π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - eps * (b - 10)) * (2 * √3) =
        π * b ^ 2 + √3 * π * b + 2 * √3 - 2 * √3 * eps * (b - 10) := by field_simp
    rw [e]; linarith
  exact le_of_mul_le_mul_right h5 r0

end CirclePacking.Turning
