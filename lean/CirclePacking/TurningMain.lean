import CirclePacking.TurningTriangle
import CirclePacking.TurningRound
import CirclePacking.TurningRing

/-!
# The turning bound for a saturated set

* `flags_ne`: there are good triangles;
* `direction`: for each direction, the total turning is paid by the triangles and leaves crossed;
* `average`: the same averaged over all directions;
* `Sat.bound`: a saturated set in general position in the disk of radius `b ≥ 100` has at most
  `π b² / (2√3) + (π/2 - ε) b + 2000` points.
-/

namespace CirclePacking.Turning

open Real Finset intervalIntegral

variable {X : Finset ℂ} {b : ℝ}

theorem flags_ne (S : Sat X b) (hb : 100 ≤ b) : (flags X).Nonempty := by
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

lemma leaves_card (S : Sat X b) (T : Star X) (hb : 100 ≤ b) : ((leaves X).card : ℝ) ≤ 8 * b := by
  have h1 : ∑ e ∈ leaves X, (0.8 : ℝ) ≤ ∑ e ∈ leaves X, b * ang 0 e.1 e.2 := by
    refine sum_le_sum ?_
    rintro ⟨p, q⟩ he
    obtain ⟨c, s, L, _⟩ := witness S he
    exact L.psi_ge hb
  rw [← mul_sum, turn T, sum_const, nsmul_eq_mul] at h1
  have := pi_lt_d2
  nlinarith

lemma Flag.side_lt {x y w : ℂ} (h : Flag X x y w) : ‖y - x‖ < 4 := by
  obtain ⟨s, _, h2, _⟩ := h.param
  rw [nsq_eq] at h2
  nlinarith [norm_nonneg (y - x), sq_nonneg s, sq_nonneg ‖y - x‖, mul_nonneg (sq_nonneg ‖y - x‖) (sq_nonneg s)]

open Classical in
/-- `1` if a corner is near the wall. -/
noncomputable def nw (b : ℝ) (x : ℂ) : ℝ := if b - 2 < ‖x‖ then 1 else 0

lemma nw_nonneg (b : ℝ) (x : ℂ) : 0 ≤ nw b x := by unfold nw; split_ifs <;> norm_num

/-- One triangle in one direction. -/
lemma tri_dir (hb : 100 ≤ b) (α : ℝ) {x y w : ℂ} (h : Flag X x y w) :
    Psi α (b - 2) x y + Psi α (b - 2) y w + Psi α (b - 2) w x ≤
      cornersAt α x y w / 2 + 102 / b * (nw b x + nw b y + nw b w) := by
  have b0 : 0 < b := by linarith
  have ρ0 : 0 < b - 2 := by linarith
  have s1 := h.side_lt
  have s2 := h.rot.side_lt
  have s3 := h.rot.rot.side_lt
  have p1 := pr_abs_le α (y - x)
  have p2 := pr_abs_le α (w - y)
  have p3 := pr_abs_le α (x - w)
  by_cases hn : ‖x‖ ≤ b - 2 ∧ ‖y‖ ≤ b - 2 ∧ ‖w‖ ≤ b - 2
  · -- inside, the reference direction is constant along lines
    have hc : convexHull ℝ {x, y, w} ⊆ Metric.closedBall (0 : ℂ) (b - 2) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [mem_closedBall_zero_iff]
      rcases hz with rfl | rfl | rfl
      exacts [hn.1, hn.2.1, hn.2.2]
    have := tri_bound (e := 0) ρ0 h.ne h.rot.ne h.rot.rot.ne (α := α) (fun z hz z' hz' e => by
      have m1 := mem_closedBall_zero_iff.1 (hc hz)
      have m2 := mem_closedBall_zero_iff.1 (hc hz')
      rw [eta, eta, max_eq_right m1, max_eq_right m2, e, sub_self, abs_zero])
    have n1 := nw_nonneg b x
    have n2 := nw_nonneg b y
    have n3 := nw_nonneg b w
    have : 0 ≤ 102 / b * (nw b x + nw b y + nw b w) := by positivity
    linarith
  · have hc : convexHull ℝ {x, y, w} ⊆ Metric.closedBall x 4 := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases hz with rfl | rfl | rfl
      · simp
      · exact s1.le
      · rw [norm_sub_rev]; exact s3.le
    have := tri_bound (e := 17 / b) ρ0 h.ne h.rot.ne h.rot.rot.ne (α := α) (fun z hz z' hz' e => by
      have m1 := hc hz
      have m2 := hc hz'
      rw [Metric.mem_closedBall] at m1 m2
      have m3 : ‖z - z'‖ ≤ 8 := by
        rw [← dist_eq_norm]; linarith [dist_triangle_right z z' x]
      refine (eta_lip ρ0 e).trans ?_
      rw [div_le_div_iff₀ ρ0 b0]
      nlinarith)
    have n1 : 1 ≤ nw b x + nw b y + nw b w := by
      have a1 := nw_nonneg b x
      have a2 := nw_nonneg b y
      have a3 := nw_nonneg b w
      by_contra hh
      push Not at hh
      refine hn ⟨?_, ?_, ?_⟩ <;> by_contra h' <;> push Not at h'
      · have : nw b x = 1 := by simp [nw, h']
        linarith
      · have : nw b y = 1 := by simp [nw, h']
        linarith
      · have : nw b w = 1 := by simp [nw, h']
        linarith
    have h5 : 17 / b * (|pr α (y - x)| + |pr α (w - y)| + |pr α (x - w)|) ≤ 17 / b * 12 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : 102 / b * 1 ≤ 102 / b * (nw b x + nw b y + nw b w) :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have h7 : 17 / b * 12 / 2 = 102 / b := by ring
    linarith

/-- Few good triangles are near the wall. -/
lemma near_sum (S : Sat X b) (T : Star X) (hb : 100 ≤ b) :
    ∑ f ∈ flags X, (nw b f.1 + nw b f.2.1 + nw b f.2.2) ≤ 288 * b := by
  classical
  have a1 := sum_rot (X := X) (fun x _ _ => nw b x)
  have a2 := sum_rot (X := X) (fun _ y _ => nw b y)
  rw [sum_add_distrib, sum_add_distrib, a2, a1]
  have h1 : ∑ f ∈ flags X, nw b f.1 = ∑ v ∈ X, nw b v * ∑ f ∈ flags X, (if f.1 = v then (1 : ℝ) else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f hf => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos (mem_flags.1 hf).1]
  have h2 : ∑ v ∈ X, nw b v * ∑ f ∈ flags X, (if f.1 = v then (1 : ℝ) else 0) ≤ ∑ v ∈ X, nw b v * 12 :=
    sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (degree_le T S.sep hv) (nw_nonneg b v)
  have h3 : ∑ v ∈ X, nw b v = ((X.filter fun v => b - 2 < ‖v‖).card : ℝ) := by
    simp only [nw]; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have h4 := card_near (Y := X.filter fun v => b - 2 < ‖v‖) hb
    (fun x hx y hy => S.sep x (mem_filter.1 hx).1 y (mem_filter.1 hy).1)
    (fun x hx => S.disk x (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2)
  rw [← sum_mul, h3] at h2
  rw [h1]; linarith

/-- For each direction, the turning of the wall is paid by the triangles and the leaves. -/
theorem direction (S : Sat X b) (T : Star X) (hb : 100 ≤ b) (α : ℝ) :
    b * J - 11280 ≤ ∑ e ∈ leaves X, |pr α (e.2 - e.1)| * d6 (tl e.1 e.2) +
      ∑ f ∈ flags X, cornersAt α f.1 f.2.1 f.2.2 / 6 := by
  have b0 : 0 < b := by linarith
  have h1 := leaf_sum S T hb α
  have hc := leaves_card S T hb
  have h2 : ∑ e ∈ leaves X, (|pr α (e.2 - e.1)| * (d6 (tl e.1 e.2) + 14 / b) + 130 / b) ≤
      ∑ e ∈ leaves X, |pr α (e.2 - e.1)| * d6 (tl e.1 e.2) + 1488 := by
    have : ∀ e ∈ leaves X, |pr α (e.2 - e.1)| * (d6 (tl e.1 e.2) + 14 / b) + 130 / b ≤
        |pr α (e.2 - e.1)| * d6 (tl e.1 e.2) + 186 / b := by
      rintro ⟨p, q⟩ he
      obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 he
      have h3 := (pr_abs_le α (q - p)).trans hw.side_lt.le
      have h4 : |pr α (q - p)| * (14 / b) ≤ 4 * (14 / b) := mul_le_mul_of_nonneg_right h3 (by positivity)
      have h5 : (186 : ℝ) / b = 4 * (14 / b) + 130 / b := by ring
      simp only; linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have : ((leaves X).card : ℝ) * (186 / b) ≤ 8 * b * (186 / b) := mul_le_mul_of_nonneg_right hc (by positivity)
    have e : 8 * b * (186 / b) = 1488 := by field_simp; norm_num
    linarith
  have h3 : ∑ e ∈ leaves X, Psi α (b - 2) e.1 e.2 = ∑ f ∈ flags X, Psi α (b - 2) f.1 f.2.1 :=
    (chain T.gen (Psi α (b - 2)) (fun x y a _ => by obtain ⟨w, hw⟩ := a; exact Psi_swap hw.ne.symm)).symm
  have h4 : 3 * ∑ f ∈ flags X, Psi α (b - 2) f.1 f.2.1 =
      ∑ f ∈ flags X, (Psi α (b - 2) f.1 f.2.1 + Psi α (b - 2) f.2.1 f.2.2 + Psi α (b - 2) f.2.2 f.1) := by
    have a1 := sum_rot (X := X) (fun x y _ => Psi α (b - 2) x y)
    have a2 := sum_rot (X := X) (fun _ y w => Psi α (b - 2) y w)
    rw [sum_add_distrib, sum_add_distrib, a2, a1]; ring
  have h5 : ∑ f ∈ flags X, (Psi α (b - 2) f.1 f.2.1 + Psi α (b - 2) f.2.1 f.2.2 + Psi α (b - 2) f.2.2 f.1) ≤
      ∑ f ∈ flags X, (3 * (cornersAt α f.1 f.2.1 f.2.2 / 6) + 102 / b * (nw b f.1 + nw b f.2.1 + nw b f.2.2)) := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf
    have := tri_dir hb α (mem_flags.1 hf)
    simp only; linarith
  have e5 := sum_add_distrib (s := flags X) (f := fun f => 3 * (cornersAt α f.1 f.2.1 f.2.2 / 6))
    (g := fun f => 102 / b * (nw b f.1 + nw b f.2.1 + nw b f.2.2))
  rw [← mul_sum, ← mul_sum] at e5
  replace h5 := h5.trans (le_of_eq e5)
  have h6 : 102 / b * ∑ f ∈ flags X, (nw b f.1 + nw b f.2.1 + nw b f.2.2) ≤ 102 / b * (288 * b) :=
    mul_le_mul_of_nonneg_left (near_sum S T hb) (by positivity)
  have h7 : 102 / b * (288 * b) = 29376 := by field_simp; norm_num
  linarith

/-! ### Averaging over directions -/

lemma int_pr (v : ℂ) : ∫ α in (0 : ℝ)..π, |pr α v| = 2 * ‖v‖ := by
  have hp := pi_pos
  have h1 : ∀ α ∈ Set.uIcc 0 π, |pr α v| = ‖v‖ * |cos (Complex.arg v - α)| := by
    intro α _; rw [pr_eq, abs_mul, abs_of_nonneg (norm_nonneg v)]
  rw [integral_congr h1, integral_const_mul]
  have h2 := integral_comp_sub_left (a := 0) (b := π) (fun x => |cos x|) (Complex.arg v)
  rw [h2, sub_zero]
  have per : Function.Periodic (fun x => |cos x|) π := by intro x; simp only [cos_add_pi, abs_neg]
  have h3 := per.intervalIntegral_add_eq (Complex.arg v - π) (-(π / 2))
  rw [sub_add_cancel, show -(π / 2) + π = π / 2 by ring] at h3
  rw [h3]
  have h4 : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2), |cos x| = cos x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  rw [integral_congr h4, integral_cos, sin_neg, sin_pi_div_two]; ring

lemma pr_cont' (v : ℂ) : Continuous fun α => |pr α v| := by unfold pr; fun_prop

theorem average (S : Sat X b) (T : Star X) (hb : 100 ≤ b) :
    π * (b * J - 11280) ≤ ∑ e ∈ leaves X, 2 * ‖e.2 - e.1‖ * d6 (tl e.1 e.2) +
      ∑ f ∈ flags X, corners (ang f.1 f.2.1 f.2.2) (ang f.2.1 f.2.2 f.1) (ang f.2.2 f.1 f.2.1)
        ‖f.2.2 - f.2.1‖ ‖f.1 - f.2.2‖ ‖f.2.1 - f.1‖ / 3 := by
  have hp := pi_pos
  have c1 : ∀ e ∈ leaves X, IntervalIntegrable (fun α => |pr α (e.2 - e.1)| * d6 (tl e.1 e.2))
      MeasureTheory.volume 0 π := fun e _ => ((pr_cont' _).mul continuous_const).intervalIntegrable _ _
  have cc : ∀ x y w : ℂ, Continuous fun α => cornersAt α x y w := by
    intro x y w
    have k1 := pr_cont' (x - w)
    have k2 := pr_cont' (y - x)
    have k3 := pr_cont' (w - y)
    unfold cornersAt
    exact ((((k1.add k2).sub k3).mul continuous_const).add (((k2.add k3).sub k1).mul continuous_const)).add
      (((k3.add k1).sub k2).mul continuous_const)
  have c2 : ∀ f ∈ flags X, IntervalIntegrable (fun α => cornersAt α f.1 f.2.1 f.2.2 / 6)
      MeasureTheory.volume 0 π := fun f _ => ((cc _ _ _).div_const 6).intervalIntegrable _ _
  have s1 : Continuous fun α => ∑ e ∈ leaves X, |pr α (e.2 - e.1)| * d6 (tl e.1 e.2) :=
    continuous_finsetSum _ fun e _ => (pr_cont' _).mul continuous_const
  have s2 : Continuous fun α => ∑ f ∈ flags X, cornersAt α f.1 f.2.1 f.2.2 / 6 :=
    continuous_finsetSum _ fun f _ => (cc _ _ _).div_const 6
  have s12 : Continuous fun α => ∑ e ∈ leaves X, |pr α (e.2 - e.1)| * d6 (tl e.1 e.2) +
      ∑ f ∈ flags X, cornersAt α f.1 f.2.1 f.2.2 / 6 := s1.add s2
  have h1 := integral_mono_on hp.le (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    (s12.intervalIntegrable 0 π) (fun α _ => direction S T hb α)
  rw [integral_const, sub_zero, smul_eq_mul, integral_add (s1.intervalIntegrable _ _) (s2.intervalIntegrable _ _),
    integral_finsetSum c1, integral_finsetSum c2] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [integral_mul_const, int_pr]
  · refine sum_congr rfl fun f _ => ?_
    have i : ∀ v : ℂ, IntervalIntegrable (fun α => |pr α v|) MeasureTheory.volume 0 π :=
      fun v => (pr_cont' v).intervalIntegrable _ _
    have part : ∀ (u v w : ℂ) (d : ℝ), ∫ α in (0 : ℝ)..π, (|pr α u| + |pr α v| - |pr α w|) * d =
        2 * (‖u‖ + ‖v‖ - ‖w‖) * d := by
      intro u v w d
      rw [integral_mul_const, integral_sub ((i u).add (i v)) (i w), integral_add (i u) (i v), int_pr, int_pr, int_pr]
      ring
    have j : ∀ (u v w : ℂ) (d : ℝ), IntervalIntegrable (fun α => (|pr α u| + |pr α v| - |pr α w|) * d)
        MeasureTheory.volume 0 π := fun u v w d => (((i u).add (i v)).sub (i w)).mul_const d
    rw [integral_div]
    unfold cornersAt corners
    rw [integral_add ((j _ _ _ _).add (j _ _ _ _)) (j _ _ _ _), integral_add (j _ _ _ _) (j _ _ _ _),
      part, part, part]
    ring

/-! ### The bound -/

theorem Sat.main (S : Sat X b) (hb : 100 ≤ b) :
    b * J - 11280 ≤ K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3 + 1600) := by
  have hp := pi_pos
  have b0 : 0 < b := by linarith
  have T := S.star hb (flags_ne S hb)
  have h1 := average S T hb
  have hc := leaves_card S T hb
  -- leaves
  have h2 : ∑ e ∈ leaves X, 2 * ‖e.2 - e.1‖ * d6 (tl e.1 e.2) ≤ π * K * ∑ e ∈ leaves X,
      (b ^ 2 / 2 * ang 0 e.1 e.2 - crs e.1 e.2 / 2 + √3 / 2 * b * ang 0 e.1 e.2 - √3 - t ‖e.2 - e.1‖ + 200 / b) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    rintro ⟨p, q⟩ he
    obtain ⟨c, s, L, _⟩ := witness S he
    have := mul_le_mul_of_nonneg_left (L.leaf_waste hb) hp.le
    have e : π * (2 / π * ‖q - p‖ * d6 (tl p q)) = 2 * ‖q - p‖ * d6 (tl p q) := by field_simp
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    ring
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
  have h8 : ∑ e ∈ leaves X, (b ^ 2 / 2 * ang 0 e.1 e.2 - crs e.1 e.2 / 2 + √3 / 2 * b * ang 0 e.1 e.2 - √3 -
      t ‖e.2 - e.1‖ + 200 / b) = b ^ 2 * π - (∑ e ∈ leaves X, crs e.1 e.2) / 2 + √3 * b * π -
        (leaves X).card * √3 - (∑ e ∈ leaves X, t ‖e.2 - e.1‖) + (leaves X).card * (200 / b) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      h7, ← sum_div, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h8] at h2
  have h9 : ((leaves X).card : ℝ) * (200 / b) ≤ 1600 := by
    have : ((leaves X).card : ℝ) * (200 / b) ≤ 8 * b * (200 / b) := mul_le_mul_of_nonneg_right hc (by positivity)
    have e : 8 * b * (200 / b) = 1600 := by field_simp; norm_num
    linarith
  have PK : 0 < π * K := mul_pos hp K_pos
  have h10 : π * (b * J - 11280) ≤ π * (K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3 + 1600)) := by
    refine h1.trans ((add_le_add h2 h3).trans ?_)
    rw [← mul_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ PK.le
    linarith
  exact le_of_mul_le_mul_left h10 hp

/-- The constant `ε = √3 (√3 - √2) (√2 - 1) (2 - √3) = 0.0611…`. -/
noncomputable def eps : ℝ := √3 * (√3 - √2) * (√2 - 1) * (2 - √3)

theorem Sat.bound (S : Sat X b) (hb : 100 ≤ b) :
    (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + (π / 2 - eps) * b + 2000 := by
  have h := S.main hb
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have r0 : 0 < 2 * √3 := by positivity
  have K1 : 2.48 ≤ K := by unfold K; linarith
  have hJ : J = 2 * √3 * eps * K := by
    have := epsilon_eq
    rw [div_eq_iff (mul_pos r0 K_pos).ne'] at this
    rw [this, eps]; ring
  have h1 : K * (2 * √3 * eps * b) - 11280 ≤ K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3 + 1600) := by
    refine le_trans (le_of_eq ?_) h
    rw [hJ]; ring
  have h2 : (11280 : ℝ) ≤ K * 4549 := by nlinarith
  have h3 : K * (2 * √3 * eps * b) ≤ K * (π * b ^ 2 + √3 * π * b - 2 * √3 * X.card + 2 * √3 + 1600 + 4549) := by
    linarith
  have h4 := le_of_mul_le_mul_left h3 K_pos
  have h5 : (X.card : ℝ) * (2 * √3) ≤ (π * b ^ 2 / (2 * √3) + (π / 2 - eps) * b + 2000) * (2 * √3) := by
    have e : (π * b ^ 2 / (2 * √3) + (π / 2 - eps) * b + 2000) * (2 * √3) =
        π * b ^ 2 + √3 * π * b - 2 * √3 * eps * b + 4000 * √3 := by field_simp; ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right h5 r0

end CirclePacking.Turning
