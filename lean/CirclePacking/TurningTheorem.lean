import CirclePacking.TurningMain
import CirclePacking.TurningRing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The turning bound

`turning_bound`: any set of points in a disk of radius `b ≥ 10` with mutual distances at least 2 has at most

  `π b² / (2√3) + (π/2) b + 1 - ε (b - 10)`, `ε = √3 (√3 - √2) (√2 - 1) (2 - √3) > 0.061`,

points. Without the last term this is Oler's bound (1961). `unit_circles`: the same for unit circles without overlap in
a circle of radius `R`. `turning_bound_all`: a version for every `b ≥ 0`, with a larger constant.

What is left after `Sat.bound` is to bring an arbitrary set into general position and to fill it up: stretch it a
little, move the points a little, add points while possible, shrink it a little, and let the changes tend to 0.
-/

namespace CirclePacking.Turning

open Real Finset MeasureTheory Filter Topology

/-- A circle through three points has only one centre. -/
lemma centre_unique {x y w c c' : ℂ} (hxy : y ≠ x) (hxw : w ≠ x) (hyw : w ≠ y)
    (h1 : nsq (y - c) = nsq (x - c)) (h2 : nsq (w - c) = nsq (x - c))
    (h1' : nsq (y - c') = nsq (x - c')) (h2' : nsq (w - c') = nsq (x - c')) : c = c' := by
  have e1 : dt (y - x) (c - c') = 0 := by
    simp only [nsq, dt, Complex.sub_re, Complex.sub_im] at *; linarith
  have e2 : dt (w - x) (c - c') = 0 := by
    simp only [nsq, dt, Complex.sub_re, Complex.sub_im] at *; linarith
  by_cases hD : crs (y - x) (w - x) = 0
  · exfalso
    obtain ⟨a, ha⟩ : ∃ a, a = y - x := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = w - x := ⟨_, rfl⟩
    have a0 := nsq_pos (sub_ne_zero.2 hxy)
    have e0 := nsq_pos (sub_ne_zero.2 hxw)
    have f1 : nsq a = 2 * dt a (c - x) := by
      rw [ha]; simp only [nsq, dt, Complex.sub_re, Complex.sub_im] at *; linarith
    have f2 : nsq e = 2 * dt e (c - x) := by
      rw [he]; simp only [nsq, dt, Complex.sub_re, Complex.sub_im] at *; linarith
    rw [← ha, ← he] at hD
    rw [← ha] at a0
    rw [← he] at e0
    have g1 : a.re * nsq e = e.re * nsq a := by
      rw [f1, f2]; simp only [crs] at hD; simp only [dt]; linear_combination 2 * (c - x).im * hD
    have g2 : a.im * nsq e = e.im * nsq a := by
      rw [f1, f2]; simp only [crs] at hD; simp only [dt]; linear_combination (-2) * (c - x).re * hD
    have g3 : nsq a * nsq e ^ 2 = nsq e * nsq a ^ 2 := by
      have : nsq a * nsq e ^ 2 = (a.re * nsq e) ^ 2 + (a.im * nsq e) ^ 2 := by simp only [nsq]; ring
      rw [this, g1, g2]; simp only [nsq]; ring
    have g4 : nsq a = nsq e := by
      have : nsq a * nsq e * (nsq e - nsq a) = 0 := by linear_combination g3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_pos a0 e0).ne'
      · linarith
    rw [g4] at g1 g2
    have : a = e := Complex.ext (mul_right_cancel₀ e0.ne' g1) (mul_right_cancel₀ e0.ne' g2)
    rw [ha, he] at this
    exact hyw (sub_left_injective this).symm
  · have r1 : crs (y - x) (w - x) * (c - c').re = 0 := by
      simp only [crs, dt] at *; linear_combination (w - x).im * e1 - (y - x).im * e2
    have r2 : crs (y - x) (w - x) * (c - c').im = 0 := by
      simp only [crs, dt] at *; linear_combination (y - x).re * e2 - (w - x).re * e1
    have s1 := (mul_eq_zero.1 r1).resolve_left hD
    have s2 := (mul_eq_zero.1 r2).resolve_left hD
    exact sub_eq_zero.1 (Complex.ext s1 s2)

lemma line_null {x : ℂ} (hx : x ≠ 0) : volume {z : ℂ | crs x z = 0} = 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := x.re • Complex.imLm - x.im • Complex.reLm
  have e : {z : ℂ | crs x z = 0} = (LinearMap.ker L : Set ℂ) := by
    ext z; simp [L, crs]
  rw [e]
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have h1 : (⟨-x.im, x.re⟩ : ℂ) ∈ LinearMap.ker L := by rw [h]; trivial
  have h2 : x.re * x.re + x.im * x.im = 0 := by simpa [L] using h1
  have := nsq_pos hx
  simp only [nsq] at this; linarith

/-- In general position and not containing the middle. -/
def Gen (Y : Finset ℂ) : Prop := Generic Y ∧ (0 : ℂ) ∉ Y

/-- Almost every point can be added without losing general position. -/
lemma gen_insert {Y : Finset ℂ} (G : Gen Y) {U : Set ℂ} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ z ∈ U, z ∉ Y ∧ Gen (insert z Y) := by
  classical
  obtain ⟨G, G0⟩ := G
  let C : ℂ × ℂ × ℂ → Set ℂ := fun f => {z | f.2.1 ≠ f.1 ∧ f.2.2 ≠ f.1 ∧ f.2.2 ≠ f.2.1 ∧ ∃ c : ℂ,
    nsq (f.2.1 - c) = nsq (f.1 - c) ∧ nsq (f.2.2 - c) = nsq (f.1 - c) ∧ nsq (z - c) = nsq (f.1 - c)}
  let B : Set ℂ := ((insert 0 Y : Finset ℂ) : Set ℂ) ∪ (⋃ x ∈ Y, {z : ℂ | crs x z = 0}) ∪ ⋃ f ∈ Y ×ˢ Y ×ˢ Y, C f
  have hB : volume B = 0 := by
    refine measure_union_null (measure_union_null (Finset.measure_zero _ _) ?_) ?_
    · exact (measure_biUnion_null_iff Y.countable_toSet).2 fun x hx => line_null (by rintro rfl; exact G0 hx)
    · refine (measure_biUnion_null_iff (Y ×ˢ Y ×ˢ Y).countable_toSet).2 ?_
      rintro ⟨x, y, w⟩ _
      by_cases h : ∃ c₀, y ≠ x ∧ w ≠ x ∧ w ≠ y ∧ nsq (y - c₀) = nsq (x - c₀) ∧ nsq (w - c₀) = nsq (x - c₀)
      · obtain ⟨c₀, n1, n2, n3, h1, h2⟩ := h
        refine measure_mono_null ?_ (Measure.addHaar_sphere volume c₀ ‖x - c₀‖)
        rintro z ⟨_, _, _, c, h3, h4, h5⟩
        rw [centre_unique n1 n2 n3 h3 h4 h1 h2] at h5
        rw [mem_sphere_iff_norm]; exact norm_eq_iff.2 h5
      · have : C (x, y, w) = ∅ := by
          ext z; simp only [C, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨n1, n2, n3, c, h3, h4, _⟩
          exact h ⟨c, n1, n2, n3, h3, h4⟩
        rw [this]; exact measure_empty
  have h1 : volume (U \ B) ≠ 0 := by
    rw [measure_sdiff_null hB]; exact (hU.measure_pos volume ne).ne'
  obtain ⟨z, hz, hzB⟩ := nonempty_of_measure_ne_zero h1
  have z1 : z ≠ 0 ∧ z ∉ Y := by
    constructor
    · rintro rfl; exact hzB (Or.inl (Or.inl (by simp)))
    · intro h; exact hzB (Or.inl (Or.inl (by simp [h])))
  have z2 : ∀ x ∈ Y, crs x z ≠ 0 := fun x hx h => hzB (Or.inl (Or.inr (Set.mem_biUnion hx h)))
  have z3 : ∀ x ∈ Y, ∀ y ∈ Y, ∀ w ∈ Y, y ≠ x → w ≠ x → w ≠ y → ∀ c : ℂ, nsq (y - c) = nsq (x - c) →
      nsq (w - c) = nsq (x - c) → nsq (z - c) ≠ nsq (x - c) := by
    intro x hx y hy w hw n1 n2 n3 c h2 h3 h4
    refine hzB (Or.inr (Set.mem_biUnion (x := (x, y, w)) ?_ ⟨n1, n2, n3, c, h2, h3, h4⟩))
    simp [hx, hy, hw]
  refine ⟨z, hz, z1.2, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy u hu w hw hxy hxu hyu hwx hwy hwu c h2 h3 h4
    rcases mem_insert.1 hx with rfl | hx1
    · have hy := mem_of_mem_insert_of_ne hy hxy.symm
      have hu := mem_of_mem_insert_of_ne hu hxu.symm
      have hw := mem_of_mem_insert_of_ne hw hwx
      exact z3 y hy u hu w hw hyu.symm hwy hwu c (by rw [h2, h3]) (by rw [h2, h4]) h2.symm
    rcases mem_insert.1 hy with rfl | hy1
    · have hu := mem_of_mem_insert_of_ne hu hyu.symm
      have hw := mem_of_mem_insert_of_ne hw hwy
      exact z3 x hx1 u hu w hw hxu.symm hwx hwu c h3 h4 h2
    rcases mem_insert.1 hu with rfl | hu1
    · have hw := mem_of_mem_insert_of_ne hw hwu
      exact z3 x hx1 y hy1 w hw hxy.symm hwx hwy c h2 h4 h3
    rcases mem_insert.1 hw with rfl | hw1
    · exact z3 x hx1 y hy1 u hu1 hxy.symm hxu.symm hyu.symm c h2 h3 h4
    exact G.circ x hx1 y hy1 u hu1 w hw1 hxy hxu hyu hwx hwy hwu c h2 h3 h4
  · intro x hx y hy hxy
    rcases mem_insert.1 hx with rfl | hx1
    · have hy := mem_of_mem_insert_of_ne hy hxy.symm
      rw [crs_swap]; exact neg_ne_zero.2 (z2 y hy)
    rcases mem_insert.1 hy with rfl | hy1
    · exact z2 x hx1
    exact G.line x hx1 y hy1 hxy
  · rw [mem_insert]; rintro (h | h)
    · exact z1.1 h.symm
    · exact G0 h

/-- Stretch by `1 + δ` and move every point by less than `δ/2`. -/
lemma perturb {δ : ℝ} (hδ : 0 < δ) (X : Finset ℂ) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    ∃ Y : Finset ℂ, Gen Y ∧ Y.card = X.card ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 < ‖y - y'‖) ∧
      ∀ y ∈ Y, ∃ x ∈ X, ‖y - ((1 + δ : ℝ) : ℂ) * x‖ < δ / 2 := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ⟨⟨by simp, by simp⟩, by simp⟩, rfl, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨Y, G, hc, hs, hn⟩ := ih fun x hx y hy => sep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    obtain ⟨z, hz, hzY, hG⟩ := gen_insert G (U := Metric.ball (((1 + δ : ℝ) : ℂ) * a) (δ / 2)) Metric.isOpen_ball
      ⟨_, Metric.mem_ball_self (by positivity)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have far : ∀ y ∈ Y, 2 < ‖y - z‖ := by
      intro y hy
      obtain ⟨x, hx, h1⟩ := hn y hy
      have h2 := sep x (mem_insert_of_mem hx) a (mem_insert_self a S) (by rintro rfl; exact ha hx)
      have h3 : ‖((1 + δ : ℝ) : ℂ) * x - ((1 + δ : ℝ) : ℂ) * a‖ = (1 + δ) * ‖x - a‖ := by
        rw [← mul_sub, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
      have h4 := norm_sub_le_norm_sub_add_norm_sub (((1 + δ : ℝ) : ℂ) * x) y (((1 + δ : ℝ) : ℂ) * a)
      have h5 := norm_sub_le_norm_sub_add_norm_sub y z (((1 + δ : ℝ) : ℂ) * a)
      rw [norm_sub_rev _ y] at h4
      nlinarith
    refine ⟨insert z Y, hG, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hzY, card_insert_of_notMem ha, hc]
    · intro y hy y' hy' hne
      rcases mem_insert.1 hy with rfl | hy1
      · rw [norm_sub_rev]; exact far y' (mem_of_mem_insert_of_ne hy' hne.symm)
      · rcases mem_insert.1 hy' with rfl | hy1'
        · exact far y hy1
        · exact hs y hy1 y' hy1' hne
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨a, mem_insert_self a S, hz⟩
      · obtain ⟨x, hx, h⟩ := hn y hy
        exact ⟨x, mem_insert_of_mem hx, h⟩

/-- A set in general position with distances more than 2 in the open disk of radius `r`. -/
def Good (r : ℝ) (Y : Finset ℂ) : Prop :=
  Gen Y ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 < ‖y - y'‖) ∧ ∀ y ∈ Y, ‖y‖ < r

/-- Fill up: a largest such set comes within distance 2 of every point of the disk. -/
lemma fill {r : ℝ} (hr : 0 < r) {Y₀ : Finset ℂ} (h₀ : Good r Y₀) :
    ∃ Y, Good r Y ∧ Y₀.card ≤ Y.card ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∃ y ∈ Y, ‖y - z‖ ≤ 2 := by
  classical
  let s : Set ℕ := {n | ∃ Y, Good r Y ∧ Y.card = n}
  have bdd : BddAbove s := by
    refine ⟨⌊(r + 1) ^ 2⌋₊, ?_⟩
    rintro n ⟨Y, hY, rfl⟩
    refine Nat.le_floor (card_all hr.le (fun x hx y hy h => two_le_norm.1 (hY.2.1 x hx y hy h).le) fun x hx => ?_)
    rw [nsq_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hY.2.2 x hx).le 2
  obtain ⟨Y, hY, hc⟩ := Nat.sSup_mem (s := s) ⟨_, Y₀, h₀, rfl⟩ bdd
  refine ⟨Y, hY, by rw [hc]; exact le_csSup bdd ⟨Y₀, h₀, rfl⟩, fun z hz => ?_⟩
  by_contra hn
  push Not at hn
  let V : Set ℂ := ⋂ y ∈ Y, {u | 2 < ‖y - u‖}
  have hV : IsOpen V := isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (by fun_prop)
  have hzV : z ∈ V := Set.mem_iInter₂.2 hn
  have hzc : z ∈ closure (Metric.ball (0 : ℂ) r) := by
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff]; exact hz
  obtain ⟨u, huU, huY, hG⟩ := gen_insert hY.1 (hV.inter Metric.isOpen_ball) (mem_closure_iff.1 hzc V hV hzV)
  have far : ∀ y ∈ Y, 2 < ‖y - u‖ := fun y hy => Set.mem_iInter₂.1 huU.1 y hy
  have hgood : Good r (insert u Y) := by
    refine ⟨hG, ?_, ?_⟩
    · intro y hy y' hy' hne
      rcases mem_insert.1 hy with rfl | hy1
      · rw [norm_sub_rev]; exact far y' (mem_of_mem_insert_of_ne hy' hne.symm)
      · rcases mem_insert.1 hy' with rfl | hy1'
        · exact far y hy1
        · exact hY.2.1 y hy1 y' hy1' hne
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_ball_zero_iff.1 huU.2
      · exact hY.2.2 y hy
  have := le_csSup bdd (show (insert u Y).card ∈ s from ⟨_, hgood, rfl⟩)
  rw [card_insert_of_notMem huY, hc] at this
  omega

/-- The bound as a function of `b`. -/
noncomputable def bound (b : ℝ) : ℝ := π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - eps * (b - 10)

lemma eps_bounds : 0.061 < eps ∧ eps < 0.063 := by
  refine ⟨epsilon_gt, ?_⟩
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  have h1 : (√3 - √2) * (√2 - 1) ≤ 0.32 * 0.42 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h0 : 0 ≤ (√3 - √2) * (√2 - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : √3 * (2 - √3) ≤ 1.7321 * 0.27 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h3 := mul_le_mul h1 h2 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  unfold eps; linarith

lemma bound_mono {b b' : ℝ} (h0 : 0 ≤ b) (h : b ≤ b') : bound b ≤ bound b' := by
  have hp := pi_gt_three
  have he := eps_bounds.2
  have h1 : b ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (π / 2 - eps) * b ≤ (π / 2 - eps) * b' := mul_le_mul_of_nonneg_left h (by linarith)
  have h3 : π * b ^ 2 / (2 * √3) ≤ π * b' ^ 2 / (2 * √3) := by gcongr
  unfold bound; linarith

/-- Shrink a filled set slightly: it is saturated, so `Sat.bound` applies. -/
lemma good_bound {r : ℝ} (hr : 10 < r) {Y : Finset ℂ} (h : Good r Y)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r → ∃ y ∈ Y, ‖y - z‖ ≤ 2) : (Y.card : ℝ) ≤ bound r := by
  classical
  obtain ⟨⟨G, _⟩, hs, hd⟩ := h
  have ev : ∀ d m : ℝ, m < d → ∀ᶠ l : ℝ in 𝓝[<] 1, m ≤ l * d := by
    intro d m hm
    have : Tendsto (fun l : ℝ => l * d) (𝓝[<] 1) (𝓝 (1 * d)) :=
      ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at this
    exact (this.eventually (lt_mem_nhds hm)).mono fun l hl => hl.le
  have e1 : ∀ᶠ l : ℝ in 𝓝[<] 1, ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ l * ‖y - y'‖ := by
    rw [Filter.eventually_all_finset]; intro y hy
    rw [Filter.eventually_all_finset]; intro y' hy'
    by_cases hne : y = y'
    · exact Eventually.of_forall fun l h => absurd hne h
    · exact (ev _ _ (hs y hy y' hy' hne)).mono fun l hl _ => hl
  obtain ⟨l, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and (ev r 10 hr)).and
    (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)).and (ev 1 (1 / 2) (by norm_num))).exists
  have l0 : 0 < l := by linarith
  have lc : (l : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
  have nl : ∀ u v : ℂ, nsq ((l : ℂ) * u - (l : ℂ) * v) = l ^ 2 * nsq (u - v) := by
    intro u v; simp [nsq]; ring
  have cl : ∀ u v : ℂ, crs ((l : ℂ) * u) ((l : ℂ) * v) = l ^ 2 * crs u v := by
    intro u v; simp [crs]; ring
  have inj : Function.Injective fun z : ℂ => (l : ℂ) * z := mul_right_injective₀ lc
  have l2 : l ^ 2 ≠ 0 := by positivity
  have S : Sat (Y.image fun z => (l : ℂ) * z) (l * r) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [forall_mem_image]
      intro x hx y hy z hz w hw a1 a2 a3 a4 a5 a6 c c1 c2 c3
      obtain ⟨c', rfl⟩ : ∃ c', c = (l : ℂ) * c' := ⟨c / l, by field_simp⟩
      rw [nl, nl] at c1 c2 c3
      exact G.circ x hx y hy z hz w hw (fun e => a1 (by rw [e])) (fun e => a2 (by rw [e])) (fun e => a3 (by rw [e]))
        (fun e => a4 (by rw [e])) (fun e => a5 (by rw [e])) (fun e => a6 (by rw [e])) c'
        (mul_left_cancel₀ l2 c1) (mul_left_cancel₀ l2 c2) (mul_left_cancel₀ l2 c3)
    · simp only [forall_mem_image]
      intro x hx y hy a1
      rw [cl]; exact mul_ne_zero l2 (G.line x hx y hy fun e => a1 (by rw [e]))
    · simp only [forall_mem_image]
      intro x hx y hy a1
      have := h1 x hx y hy fun e => a1 (by rw [e])
      rw [nl, nsq_eq]; nlinarith
    · simp only [forall_mem_image]
      intro x hx
      rw [nsq_eq, norm_mul, Complex.norm_real, norm_of_nonneg l0.le]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hd x hx).le l0.le) 2
    · intro z hz
      have hz' : ‖z‖ ≤ l * r := by rw [nsq_eq] at hz; exact le_of_sq_le_sq hz (by positivity)
      obtain ⟨y, hy, h5⟩ := hf (z / l) (by
        rw [norm_div, Complex.norm_real, norm_of_nonneg l0.le, div_le_iff₀ l0]; linarith)
      refine ⟨_, mem_image_of_mem _ hy, norm_lt_two.1 ?_⟩
      have e : (l : ℂ) * y - z = (l : ℂ) * (y - z / l) := by field_simp
      rw [e, norm_mul, Complex.norm_real, norm_of_nonneg l0.le]
      nlinarith [norm_nonneg (y - z / l)]
  have := S.bound h2
  rw [card_image_of_injective _ inj] at this
  exact this.trans (bound_mono (by positivity) (by nlinarith))

/-- **The turning bound.** Points in a disk of radius `b ≥ 10` with mutual distances at least 2. -/
theorem turning_bound {b : ℝ} (h : 10 ≤ b) (X : Finset ℂ) (disk : ∀ x ∈ X, ‖x‖ ≤ b)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - √3 * (√3 - √2) * (√2 - 1) * (2 - √3) * (b - 10) := by
  change (X.card : ℝ) ≤ bound b
  have key : ∀ δ : ℝ, 0 < δ → (X.card : ℝ) ≤ bound ((1 + 2 * δ) * b) := by
    intro δ hδ
    obtain ⟨Y, G, hc, hs, hn⟩ := perturb hδ X sep
    have good : Good ((1 + 2 * δ) * b) Y := by
      refine ⟨G, hs, fun y hy => ?_⟩
      obtain ⟨x, hx, h1⟩ := hn y hy
      have h2 : ‖((1 + δ : ℝ) : ℂ) * x‖ ≤ (1 + δ) * b := by
        rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (disk x hx) (by positivity)
      have h3 := norm_le_norm_add_norm_sub' y (((1 + δ : ℝ) : ℂ) * x)
      nlinarith
    obtain ⟨Y', h1, h2, h3⟩ := fill (by positivity) good
    have h4 := good_bound (by nlinarith) h1 h3
    have h5 : (X.card : ℝ) ≤ Y'.card := by rw [← hc]; exact_mod_cast h2
    exact h5.trans h4
  have lim : Tendsto (fun δ : ℝ => bound ((1 + 2 * δ) * b)) (𝓝[>] 0) (𝓝 (bound ((1 + 2 * 0) * b))) := by
    have : Continuous fun δ : ℝ => bound ((1 + 2 * δ) * b) := by unfold bound; fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero, one_mul] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)

/-- The same for every disk. When `b < 10`, comparing areas is enough. -/
theorem turning_bound_all {b : ℝ} (hb : 0 ≤ b) (X : Finset ℂ) (disk : ∀ x ∈ X, ‖x‖ ≤ b)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + (π / 2 - √3 * (√3 - √2) * (√2 - 1) * (2 - √3)) * b + 16 := by
  have e := eps_bounds.2
  rcases lt_or_ge b 10 with h | h
  · have h1 := card_all hb (fun x hx y hy e => two_le_norm.1 (sep x hx y hy e)) (fun x hx => by
      rw [nsq_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (disk x hx) 2)
    obtain ⟨r1, r2⟩ := sqrt3_bounds
    have h2 : 0.9 * b ^ 2 ≤ π * b ^ 2 / (2 * √3) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0.9 * (2 * √3) ≤ π := by linarith [pi_gt_d2]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg b)]
    have h3 : 1.5 * b ≤ (π / 2 - eps) * b := mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) hb
    change (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + (π / 2 - eps) * b + 16
    nlinarith
  · have h1 : (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + π / 2 * b + 1 - eps * (b - 10) := turning_bound h X disk sep
    change (X.card : ℝ) ≤ π * b ^ 2 / (2 * √3) + (π / 2 - eps) * b + 16
    linarith

/-- **Unit circles in a circle of radius `R`.** The centres `x` of circles of radius 1 inside the disk of radius `R`
satisfy `‖x‖ ≤ R - 1`, and circles without overlap have centres at distance at least 2. -/
theorem unit_circles {R : ℝ} (hR : 11 ≤ R) (X : Finset ℂ)
    (inside : ∀ x ∈ X, Metric.closedBall x 1 ⊆ Metric.closedBall 0 R)
    (disjoint : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (Metric.ball x 1) (Metric.ball y 1)) :
    (X.card : ℝ) ≤ π * (R - 1) ^ 2 / (2 * √3) +
      π / 2 * (R - 1) + 1 - √3 * (√3 - √2) * (√2 - 1) * (2 - √3) * (R - 11) := by
  rw [show R - 11 = R - 1 - 10 by ring]
  refine turning_bound (by linarith) X (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · by_cases h0 : x = 0
    · rw [h0, norm_zero]; linarith
    · have n0 : 0 < ‖x‖ := norm_pos_iff.2 h0
      have h1 : x + ((1 / ‖x‖ : ℝ) : ℂ) * x ∈ Metric.closedBall x 1 := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
        field_simp; exact le_rfl
      have h2 := mem_closedBall_zero_iff.1 (inside x hx h1)
      have h3 : x + ((1 / ‖x‖ : ℝ) : ℂ) * x = ((1 + 1 / ‖x‖ : ℝ) : ℂ) * x := by push_cast; ring
      rw [h3, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)] at h2
      have h4 : (1 + 1 / ‖x‖) * ‖x‖ = ‖x‖ + 1 := by field_simp
      linarith
  · by_contra hh
    push Not at hh
    have m : ((1 / 2 : ℝ) : ℂ) * (x + y) ∈ Metric.ball x 1 ∩ Metric.ball y 1 := by
      have a : ‖x - y‖ / 2 < 1 := by linarith
      constructor
      · rw [mem_ball_iff_norm, show ((1 / 2 : ℝ) : ℂ) * (x + y) - x = ((-(1 / 2) : ℝ) : ℂ) * (x - y) by push_cast; ring,
          norm_mul, Complex.norm_real, norm_neg, norm_of_nonneg (by norm_num)]; linarith
      · rw [mem_ball_iff_norm, show ((1 / 2 : ℝ) : ℂ) * (x + y) - y = ((1 / 2 : ℝ) : ℂ) * (x - y) by push_cast; ring,
          norm_mul, Complex.norm_real, norm_of_nonneg (by norm_num)]; linarith
    exact Set.disjoint_iff.1 (disjoint x hx y hy hxy) m

end CirclePacking.Turning
