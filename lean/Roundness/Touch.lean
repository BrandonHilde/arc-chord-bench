import Mathlib

/-!
# The largest ball in a convex body, and a pair of opposite points close to it

For a compact convex body in dimension `N`, the largest ball inside touches the boundary in two
directions at an angle whose cosine is at most `-1/N`. This forces two opposite boundary points
(seen from the centre) at distance at most `R √(2N/(N+1))` from the centre.
-/

open Set Filter Topology

namespace Roundness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The directions in which the ball touches the boundary. -/
def touch (K : Set E) (c : E) (R : ℝ) : Set E := {u | ‖u‖ = 1 ∧ c + R • u ∈ frontier K}

theorem largest_ball [Nontrivial E] {K : Set E} (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (c : E) (R : ℝ), 0 < R ∧ Metric.closedBall c R ⊆ K ∧
      ∀ w : E, ∃ u ∈ touch K c R, inner ℝ w u ≤ 0 := by
  have ne : (Kᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact noncompact_univ E hK
  have cl : closure Kᶜ = (interior K)ᶜ := closure_compl
  obtain ⟨x, hx⟩ := hi
  obtain ⟨c, hc, hmax⟩ := hK.exists_isMaxOn ⟨x, interior_subset hx⟩
    (Metric.continuous_infDist_pt Kᶜ).continuousOn
  set R := Metric.infDist c Kᶜ with hR
  have fx : 0 < Metric.infDist x Kᶜ := by
    refine (Metric.infDist_pos_iff_notMem_closure ne).1 ?_
    rw [cl]
    exact fun h => h hx
  have R0 : 0 < R := fx.trans_le (hmax (interior_subset hx))
  have all : ∀ y, Metric.infDist y Kᶜ ≤ R := by
    intro y
    by_cases hy : y ∈ K
    · exact hmax hy
    · rw [Metric.infDist_zero_of_mem (show y ∈ Kᶜ from hy)]
      exact R0.le
  have ball : Metric.closedBall c R ⊆ K := by
    rw [← closure_ball c R0.ne', ← hK.isClosed.closure_eq]
    refine closure_mono fun y hy => ?_
    by_contra h
    have := Metric.infDist_le_dist_of_mem (x := c) (show y ∈ Kᶜ from h)
    rw [Metric.mem_ball, dist_comm] at hy
    linarith
  refine ⟨c, R, R0, ball, fun w => ?_⟩
  -- move the centre a little against `w`
  have pick : ∀ n : ℕ, ∃ y ∈ closure Kᶜ, ‖(c - (1 / ((n : ℝ) + 1)) • w) - y‖ ≤ R := by
    intro n
    obtain ⟨y, hy, e⟩ := isClosed_closure.exists_infDist_eq_dist ne.closure
      (c - (1 / ((n : ℝ) + 1)) • w)
    refine ⟨y, hy, ?_⟩
    rw [← dist_eq_norm, ← e, Metric.infDist_closure]
    exact all _
  choose y hy hd using pick
  have far : ∀ z ∈ closure Kᶜ, R ≤ ‖z - c‖ := by
    intro z hz
    have := Metric.infDist_le_dist_of_mem (x := c) hz
    rwa [Metric.infDist_closure, dist_comm, dist_eq_norm] at this
  have t0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have t1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have near : ∀ n, ‖y n - c‖ ≤ R + (1 / ((n : ℝ) + 1)) * ‖w‖ := by
    intro n
    have e : y n - c = -((c - (1 / ((n : ℝ) + 1)) • w) - y n) - (1 / ((n : ℝ) + 1)) • w := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (t0 n).le]
    linarith [hd n]
  have bdd : ∀ n, y n ∈ Metric.closedBall c (R + ‖w‖) := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := mul_le_mul_of_nonneg_right (t1 n) (norm_nonneg w)
    linarith [near n]
  obtain ⟨z, -, φ, hφ, lim⟩ := (isCompact_closedBall c (R + ‖w‖)).tendsto_subseq bdd
  have zc : z ∈ closure Kᶜ := isClosed_closure.mem_of_tendsto lim (Eventually.of_forall fun n => hy _)
  have nlim : Tendsto (fun n => ‖y (φ n) - c‖) atTop (𝓝 ‖z - c‖) := (lim.sub_const c).norm
  have tlim : Tendsto (fun n => R + (1 / ((φ n : ℝ) + 1)) * ‖w‖) atTop (𝓝 (R + 0 * ‖w‖)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).mul_const _).const_add _
  have zR : ‖z - c‖ = R := by
    refine le_antisymm ?_ (far z zc)
    have := le_of_tendsto_of_tendsto' nlim tlim fun n => near (φ n)
    simpa using this
  have side : ∀ n, inner ℝ w (y n - c) ≤ 0 := by
    intro n
    have h1 := far _ (hy n)
    have h2 := hd n
    have e : (c - (1 / ((n : ℝ) + 1)) • w) - y n = -((y n - c) + (1 / ((n : ℝ) + 1)) • w) := by abel
    rw [e, norm_neg] at h2
    have h3 := norm_add_sq_real (y n - c) ((1 / ((n : ℝ) + 1)) • w)
    rw [inner_smul_right, real_inner_comm] at h3
    have h4 : ‖y n - c + (1 / ((n : ℝ) + 1)) • w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : R ^ 2 ≤ ‖y n - c‖ ^ 2 := pow_le_pow_left₀ R0.le h1 2
    have h6 : (1 / ((n : ℝ) + 1)) * inner ℝ w (y n - c) ≤ 0 := by
      nlinarith [sq_nonneg ‖(1 / ((n : ℝ) + 1)) • w‖]
    by_contra hpos
    push Not at hpos
    linarith [mul_pos (t0 n) hpos]
  have side' : inner ℝ w (z - c) ≤ 0 :=
    le_of_tendsto' (tendsto_const_nhds.inner (lim.sub_const c)) fun n => side (φ n)
  refine ⟨R⁻¹ • (z - c), ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, zR, norm_inv, Real.norm_of_nonneg R0.le, inv_mul_cancel₀ R0.ne']
  · rw [smul_inv_smul₀ R0.ne', add_sub_cancel, frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (ball ?_), zc⟩
    rw [Metric.mem_closedBall, dist_eq_norm, zR]
  · rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 R0.le) side'

/-- Unit vectors that do not all lie on one side of a plane contain two at an angle with cosine
at most `-1/N`. -/
theorem wide_pair {T : Set E} (hT : IsClosed T) (h1 : ∀ u ∈ T, ‖u‖ = 1)
    (hN : 1 ≤ Module.finrank ℝ E) (side : ∀ w : E, ∃ u ∈ T, inner ℝ w u ≤ 0) :
    ∃ u ∈ T, ∃ w ∈ T, inner ℝ u w ≤ -1 / (Module.finrank ℝ E : ℝ) := by
  classical
  have comp : IsCompact T := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hT fun u hu => by
    rw [mem_closedBall_zero_iff, h1 u hu]
  have zero : (0 : E) ∈ closure (convexHull ℝ T) := by
    by_contra h
    obtain ⟨f, s, f0, hs⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ T).closure
      isClosed_closure h
    obtain ⟨u, hu, hle⟩ := side ((InnerProductSpace.toDual ℝ E).symm f)
    rw [InnerProductSpace.toDual_symm_apply] at hle
    have := hs u (subset_closure (subset_convexHull ℝ T hu))
    rw [map_zero] at f0
    linarith
  obtain ⟨u0, hu0, -⟩ := side 0
  obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, hmin⟩ := (comp.prod comp).exists_isMinOn ⟨(u0, u0), hu0, hu0⟩
    (continuous_inner (𝕜 := ℝ) (E := E)).continuousOn
  set m := inner ℝ u w with hm
  have low : ∀ a ∈ T, ∀ b ∈ T, m ≤ inner ℝ a b := fun a ha b hb => hmin (mk_mem_prod ha hb)
  refine ⟨u, hu, w, hw, ?_⟩
  set N := Module.finrank ℝ E with hNdef
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra hno
  push Not at hno
  rw [div_lt_iff₀ N0] at hno
  have m1 : m ≤ 1 := by
    have := real_inner_le_norm u w
    rwa [h1 u hu, h1 w hw, mul_one] at this
  have d0 : 0 < (1 + N * m) / (N + 1) := div_pos (by linarith) (by linarith)
  obtain ⟨x, hx, xd⟩ := Metric.mem_closure_iff.1 zero _ (Real.sqrt_pos.2 d0)
  rw [dist_zero_left, Real.lt_sqrt (norm_nonneg _)] at xd
  obtain ⟨ι, _, z, c, zT, zi, c0, c1, cz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have card := zi.card_le_finrank_succ.trans
    (Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (range z))))
  have card' : (Fintype.card ι : ℝ) ≤ N + 1 := by exact_mod_cast card
  have zu : ∀ i, z i ∈ T := fun i => zT (mem_range_self i)
  have sq : 1 ≤ ((N : ℝ) + 1) * ∑ i, c i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
    rw [c1, Finset.card_univ, one_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right card' (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have big : m + (1 - m) * ∑ i, c i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← cz, sum_inner]
    have e : m + (1 - m) * ∑ i, c i ^ 2
        = ∑ i, ∑ j, (c i * (c j * m) + if i = j then (1 - m) * c i ^ 2 else 0) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum, ← Finset.sum_mul, c1, one_mul]
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    split_ifs with hij
    · rw [← hij, real_inner_self_eq_norm_sq, h1 _ (zu i)]
      apply le_of_eq
      ring
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (low _ (zu i) _ (zu j)) (c0 j).le) (c0 i).le
  have := big.trans_lt xd
  rw [lt_div_iff₀ (by linarith)] at this
  nlinarith [mul_le_mul_of_nonneg_left sq (sub_nonneg.2 m1)]

/-- The plane that touches the ball at a touching point bounds the body. -/
theorem touching_plane {K : Set E} (hK : Convex ℝ K) {c : E} {R : ℝ} (R0 : 0 < R)
    (ball : Metric.closedBall c R ⊆ K) {u : E} (hu : u ∈ touch K c R) :
    ∀ x ∈ K, inner ℝ (x - c) u ≤ R := by
  have ci : c ∈ interior K :=
    interior_mono ball (by rw [interior_closedBall c R0.ne']; exact Metric.mem_ball_self R0)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hu.2.2
  have hle : ∀ x ∈ K, f x ≤ f (c + R • u) := by
    have h : closure (interior K) ⊆ {x | f x ≤ f (c + R • u)} :=
      closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
    rw [hK.closure_interior_eq_closure_of_nonempty_interior ⟨c, ci⟩] at h
    exact fun x hx => h (subset_closure hx)
  set l := (InnerProductSpace.toDual ℝ E).symm f with hl
  have fl : ∀ x, f x = inner ℝ l x := fun x => by rw [hl, InnerProductSpace.toDual_symm_apply]
  have h1 := hf c ci
  rw [map_add, map_smul, smul_eq_mul] at h1
  have fu : 0 < f u := by
    by_contra h
    push Not at h
    nlinarith
  have l0 : 0 < ‖l‖ := by
    rw [norm_pos_iff]
    intro h
    rw [fl, h, inner_zero_left] at fu
    exact lt_irrefl _ fu
  have h2 := hle (c + R • (‖l‖⁻¹ • l)) (ball (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ l0.ne', mul_one, Real.norm_of_nonneg R0.le]))
  rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    fl l, real_inner_self_eq_norm_sq] at h2
  have h3 : ‖l‖ ≤ f u := by
    have e : ‖l‖⁻¹ * ‖l‖ ^ 2 = ‖l‖ := by field_simp
    rw [e] at h2
    exact le_of_mul_le_mul_left (by linarith) R0
  have h4 : f u ≤ ‖l‖ := by
    rw [fl]
    simpa [hu.1] using real_inner_le_norm l u
  have h5 : l = ‖l‖ • u := by
    have : inner ℝ l u = ‖l‖ * ‖u‖ := by rw [← fl, hu.1, mul_one]; exact le_antisymm h4 h3
    rw [inner_eq_norm_mul_iff_real, hu.1, one_smul] at this
    exact this
  intro x hx
  have h6 := hle x hx
  rw [map_add, map_smul, smul_eq_mul, le_antisymm h4 h3] at h6
  have h7 : f x - f c = ‖l‖ * inner ℝ (x - c) u := by
    rw [← map_sub, fl, h5, inner_smul_left, real_inner_comm, norm_smul, norm_norm, hu.1]
    simp
  have h8 : ‖l‖ * inner ℝ (x - c) u ≤ ‖l‖ * R := by linarith
  exact le_of_mul_le_mul_left h8 l0

/-- **Two opposite boundary points close to the ball.** -/
theorem opposite {K : Set E} (hK : Convex ℝ K) (hc : IsCompact K) {c : E} {R k : ℝ} (R0 : 0 < R)
    (k0 : 0 ≤ k) (ball : Metric.closedBall c R ⊆ K) {u w : E} (hu : u ∈ touch K c R)
    (hw : w ∈ touch K c R) (huw : inner ℝ u w ≤ -k) :
    ∃ p : E, c + p ∈ frontier K ∧ c - p ∈ frontier K ∧ R ≤ ‖p‖ ∧
      (1 + k) / 2 * ‖p‖ ^ 2 ≤ R ^ 2 := by
  set K' : Set E := (Homeomorph.addLeft c) ⁻¹' K with hK'
  have mem : ∀ x, x ∈ K' ↔ c + x ∈ K := fun x => Iff.rfl
  have conv : Convex ℝ K' := hK.translate_preimage_right c
  have fr : ∀ x, x ∈ frontier K' ↔ c + x ∈ frontier K := by
    intro x
    rw [hK', ← Homeomorph.preimage_frontier]
    rfl
  have nb : K' ∈ 𝓝 (0 : E) := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 R0) fun x hx => ball ?_
    rw [mem_closedBall_zero_iff] at hx
    change dist (c + x) c ≤ R
    rwa [dist_eq_norm, add_sub_cancel_left]
  have comp : IsCompact K' := (Homeomorph.addLeft c).isCompact_preimage.2 hc
  have gc : Continuous (gauge K') := continuous_gauge conv nb
  have one : ∀ {x}, gauge K' x = 1 ↔ c + x ∈ frontier K := by
    intro x
    rw [gauge_eq_one_iff_mem_frontier conv nb, fr]
  have gR : ∀ v, gauge K' (R • v) = R * gauge K' v := fun v => by
    rw [gauge_smul_of_nonneg R0.le, smul_eq_mul]
  have neg : ∀ v : E, ‖v‖ = 1 → gauge K' (R • -v) ≤ 1 := by
    intro v hv
    refine gauge_le_one_of_mem (ball ?_)
    change dist (c + R • -v) c ≤ R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, hv, mul_one,
      Real.norm_of_nonneg R0.le]
  let v : ℝ → E := fun t => (1 - t) • u - t • w
  have cv : Continuous v := by fun_prop
  let F : ℝ → ℝ := fun t => gauge K' (v t) - gauge K' (-v t)
  have cF : ContinuousOn F (Icc 0 1) := ((gc.comp cv).sub (gc.comp cv.neg)).continuousOn
  have F0 : 0 ≤ F 0 := by
    have h1 : gauge K' (R • u) = 1 := one.2 hu.2
    have h2 := neg u hu.1
    rw [gR] at h1 h2
    simp only [F, v, sub_zero, one_smul, zero_smul]
    nlinarith
  have F1 : F 1 ≤ 0 := by
    have h1 : gauge K' (R • w) = 1 := one.2 hw.2
    have h2 := neg w hw.1
    rw [gR] at h1 h2
    simp only [F, v, sub_self, zero_smul, one_smul, zero_sub, neg_neg]
    nlinarith
  obtain ⟨t, ht, Ft⟩ := intermediate_value_Icc' zero_le_one cF ⟨F1, F0⟩
  have Ft' : gauge K' (v t) = gauge K' (-v t) := sub_eq_zero.1 Ft
  have vn : (1 + k) / 2 ≤ ‖v t‖ ^ 2 := by
    have e : ‖v t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 - 2 * ((1 - t) * t) * inner ℝ u w := by
      simp only [v]
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, hu.1, hw.1,
        Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [mul_one, sq_abs, conj_trivial]
      ring
    have m0 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith [ht.2]) ht.1
    have m1 := mul_le_mul_of_nonneg_left huw m0
    have ku : k ≤ 1 := by
      have := abs_real_inner_le_norm u w
      rw [hu.1, hw.1, mul_one] at this
      linarith [(abs_le.1 this).1]
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 ku) (sq_nonneg (1 - 2 * t))]
  have v0 : v t ≠ 0 := by
    intro h
    rw [h, norm_zero] at vn
    linarith
  set g := gauge K' (v t) with hg
  have g0 : 0 < g := (gauge_pos (absorbent_nhds_zero nb)
    (NormedSpace.isVonNBounded_of_isBounded _ comp.isBounded)).2 v0
  set p := g⁻¹ • v t with hp
  have vp : v t = g • p := by rw [hp, smul_inv_smul₀ g0.ne']
  have p1 : c + p ∈ frontier K := by
    rw [← one, hp, gauge_smul_of_nonneg (inv_nonneg.2 g0.le), smul_eq_mul, ← hg,
      inv_mul_cancel₀ g0.ne']
  have p2 : c - p ∈ frontier K := by
    rw [sub_eq_add_neg, ← one, hp, ← smul_neg, gauge_smul_of_nonneg (inv_nonneg.2 g0.le),
      smul_eq_mul, ← Ft', inv_mul_cancel₀ g0.ne']
  refine ⟨p, p1, p2, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine p1.2 (interior_mono ball ?_)
    rw [interior_closedBall c R0.ne', Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h
  · have h1 := touching_plane hK R0 ball hu _ (hc.isClosed.frontier_subset p1)
    have h2 := touching_plane hK R0 ball hw _ (hc.isClosed.frontier_subset p2)
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, inner_neg_left] at h2
    have h3 : g * ‖p‖ ^ 2 ≤ R := by
      have e : g * ‖p‖ ^ 2 = (1 - t) * inner ℝ p u + t * -inner ℝ p w := by
        rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, ← vp]
        simp only [v, inner_sub_right, inner_smul_right]
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 (by linarith [ht.2] : 0 ≤ 1 - t)
      have := mul_le_mul_of_nonneg_left h2 ht.1
      linarith
    have h4 : ‖v t‖ ^ 2 = g ^ 2 * ‖p‖ ^ 2 := by
      rw [vp, norm_smul, mul_pow, Real.norm_of_nonneg g0.le]
    rw [h4] at vn
    calc (1 + k) / 2 * ‖p‖ ^ 2 ≤ g ^ 2 * ‖p‖ ^ 2 * ‖p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right vn (sq_nonneg _)
      _ = (g * ‖p‖ ^ 2) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h3 2

end Roundness
