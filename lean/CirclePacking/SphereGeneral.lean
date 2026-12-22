import CirclePacking.SphereBound

/-!
# General position on a sphere

* `cone_null`: the directions of the points of a plane on the sphere have volume 0;
* `gen_insert`: near each point of the sphere there is a point that is on no plane through three points of a finite set;
* `perturb`, `fill`, `good_bound`: any set of points can be moved to general position on a slightly larger sphere, filled up,
  and shrunk again;
* `sphere_bound`: **the theorem**.
-/

namespace CirclePacking.Sphere

open Real Finset MeasureTheory Filter Topology

noncomputable section

variable {R : ℝ}

/-- Points on a sphere, no four in a plane. -/
structure Gen (R : ℝ) (Y : Finset E) : Prop where
  on : ∀ x ∈ Y, ‖x‖ = R
  gen : ∀ x ∈ Y, ∀ y ∈ Y, ∀ w ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ w → y ≠ w → z ≠ x → z ≠ y → z ≠ w → above x y w z ≠ 0

/-- A line meets a sphere at most twice. -/
lemma line_twice {x y w : E} {r : ℝ} (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hw : ‖w‖ = R) (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w)
    (h : w - x = r • (y - x)) : False := by
  have a : dot y y = dot x x := by rw [← norm_sq, ← norm_sq, hx, hy]
  have b : dot w w = dot x x := by rw [← norm_sq, ← norm_sq, hx, hw]
  obtain ⟨p, hp⟩ : ∃ p, p = y - x := ⟨_, rfl⟩
  have p0 : 0 < dot p p := dot_self_pos (by rw [hp]; exact sub_ne_zero.2 xy.symm)
  rw [← hp] at h
  have ey : y = x + p := by rw [hp]; abel
  have ew : w = x + r • p := by rw [← h]; abel
  have e1 : 2 * dot x p + dot p p = 0 := by
    have : dot y y = dot x x + 2 * dot x p + dot p p := by rw [ey]; simp [dot]; ring
    linarith
  have e2 : r * (2 * dot x p + r * dot p p) = 0 := by
    have : dot w w = dot x x + r * (2 * dot x p + r * dot p p) := by rw [ew]; simp [dot]; ring
    linarith
  have r0 : r ≠ 0 := by rintro rfl; exact xw (by rw [ew, zero_smul, add_zero])
  have e3 := (mul_eq_zero.1 e2).resolve_left r0
  have e4 : (r - 1) * dot p p = 0 := by linear_combination e3 - e1
  have r1 := (mul_eq_zero.1 e4).resolve_right p0.ne'
  exact yw (by rw [ew, ey, show r = 1 by linarith, one_smul])

/-- Three points of a sphere are not on a line. -/
lemma cr_ne' {x y w : E} (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hw : ‖w‖ = R) (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w) :
    cr (y - x) (w - x) ≠ 0 := by
  intro h0
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (y - x) (w - x)
  have e : inner ℝ (y - x) (y - x) * inner ℝ (w - x) (w - x) - inner ℝ (y - x) (w - x) * inner ℝ (y - x) (w - x) =
      dot (cr (y - x) (w - x)) (cr (y - x) (w - x)) := by simp only [inner_eq]; simp [cr, dot]; ring
  have z : dot (0 : E) 0 = 0 := by simp [dot]
  rw [e, h0, z, sqrt_zero] at h
  have n1 : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 xy.symm)
  have n2 : ‖w - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 xw.symm)
  have s := (mul_eq_zero.1 h).resolve_right (mul_ne_zero n1 n2)
  -- so `w` is on the line `x y`; a line meets a sphere at most twice
  rcases InnerProductGeometry.sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.1 s with h1 | h1
  · obtain ⟨_, r, r0, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h1
    exact line_twice hx hy hw xy xw yw hr
  · obtain ⟨_, r, r0, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 h1
    exact line_twice hx hy hw xy xw yw hr

lemma plane_null {N : E} (hN : N ≠ 0) : volume {n : E | inner ℝ n N = 0} = 0 := by
  classical
  refine measure_mono_null ?_ (tie_null {N, 0})
  intro n hn
  refine ⟨N, by simp, 0, by simp, hN, ?_⟩
  rw [← inner_eq, ← inner_eq, inner_zero_right]; exact hn

/-- Directions at a fixed angle to `N`. -/
lemma cone_null_pos {N : E} (hN : N ≠ 0) {c : ℝ} (hc : 0 < c) :
    volume {n : E | ‖n‖ < 1 ∧ n ≠ 0 ∧ inner ℝ n N = c * ‖n‖ * ‖N‖} = 0 := by
  have hp := pi_pos
  have N0 : 0 < ‖N‖ := norm_pos_iff.2 hN
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = {n : E | ‖n‖ < 1 ∧ n ≠ 0 ∧ inner ℝ n N = c * ‖n‖ * ‖N‖} := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Set E, V = fun c => {n | ‖n‖ < 1 ∧ c * ‖n‖ * ‖N‖ < inner ℝ n N} := ⟨_, rfl⟩
  have fin : ∀ c, volume (V c) ≠ ⊤ := fun c => ball_fin fun n hn => by rw [hV] at hn; exact hn.1
  have meas : ∀ c, MeasurableSet (V c) := fun c => by
    have h1 : Measurable fun n : E => c * ‖n‖ * ‖N‖ := by fun_prop
    have h2 : Measurable fun n : E => (inner ℝ n N : ℝ) := by fun_prop
    rw [hV]; exact meas_norm.inter (measurableSet_lt h1 h2)
  have vol : ∀ c, 0 ≤ c → c < 1 → volume.real (V c) = 2 * π / 3 * (1 - c) := by
    intro c h0 h1
    rw [measureReal_def, hV]
    simp only
    rw [cap_vol hN h0 h1, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  have zfin : volume Z ≠ ⊤ := ball_fin fun n hn => by rw [hZ] at hn; exact hn.1
  have key : ∀ c', 0 ≤ c' → c' < min c 1 → volume.real Z ≤ 2 * π / 3 * (min c 1 - c') := by
    intro c' h0 h1
    have h2 : c' < c := h1.trans_le (min_le_left _ _)
    have h3 : c' < 1 := h1.trans_le (min_le_right _ _)
    have sub : Z ⊆ V c' := by
      rw [hZ, hV]
      rintro n ⟨n1, n0, hn⟩
      refine ⟨n1, ?_⟩
      rw [hn, mul_assoc, mul_assoc]
      exact mul_lt_mul_of_pos_right h2 (mul_pos (norm_pos_iff.2 n0) N0)
    rcases lt_or_ge c 1 with h | h
    · rw [min_eq_left h.le]
      have s2 : V c ⊆ V c' := by
        rw [hV]
        rintro n ⟨n1, hn⟩
        refine ⟨n1, lt_of_le_of_lt ?_ hn⟩
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2.le (by positivity)
      have s3 : Z ⊆ V c' \ V c := fun n hn => ⟨sub hn, fun hh => by
        rw [hZ] at hn; rw [hV] at hh
        have := hh.2
        rw [hn.2.2] at this; exact lt_irrefl _ this⟩
      have := measureReal_mono s3 (measure_ne_top_of_subset Set.sdiff_subset (fin c'))
      rw [measureReal_sdiff s2 (meas c) (fin c'), vol c' h0 h3, vol c hc.le h] at this
      linarith
    · rw [min_eq_right h, ← vol c' h0 h3]
      exact measureReal_mono sub (fin c')
  have z : volume.real Z = 0 := by
    by_contra hh
    have v0 : 0 < volume.real Z := lt_of_le_of_ne measureReal_nonneg (Ne.symm hh)
    have m0 : 0 < min c 1 := lt_min hc one_pos
    have h := key (max 0 (min c 1 - volume.real Z / (4 * π))) (le_max_left _ _)
      (max_lt m0 (by have : 0 < volume.real Z / (4 * π) := by positivity
                     linarith))
    have h2 : min c 1 - max 0 (min c 1 - volume.real Z / (4 * π)) ≤ volume.real Z / (4 * π) := by
      have := le_max_right 0 (min c 1 - volume.real Z / (4 * π)); linarith
    have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have e : 2 * π / 3 * (volume.real Z / (4 * π)) = volume.real Z / 6 := by field_simp; ring
    rw [e] at h3; linarith
  rw [← hZ]
  exact (measureReal_eq_zero_iff zfin).1 z

lemma cone_null {N : E} (hN : N ≠ 0) (c : ℝ) :
    volume {n : E | ‖n‖ < 1 ∧ n ≠ 0 ∧ inner ℝ n N = c * ‖n‖ * ‖N‖} = 0 := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · have := cone_null_pos (neg_ne_zero.2 hN) (neg_pos.2 h)
    refine measure_mono_null ?_ this
    rintro n ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [inner_neg_right, h3, norm_neg]; ring⟩
  · refine measure_mono_null ?_ (plane_null hN)
    rintro n ⟨_, _, h3⟩
    rw [Set.mem_ofPred_eq, h3]; ring
  · exact cone_null_pos hN h

lemma above_last (x y w z : E) : above z y w x = -above x y w z := by simp [above, det]; ring
lemma above_mid (x y w z : E) : above x z w y = -above x y w z := by simp [above, det]; ring

/-- Near each point of the sphere there is a point in general position to `Y`. -/
lemma gen_insert (hR : 0 < R) {Y : Finset E} (G : Gen R Y) {U : Set E} (hU : IsOpen U) {p : E} (hp : ‖p‖ = R) (hpU : p ∈ U) :
    ∃ z ∈ U, ‖z‖ = R ∧ z ∉ Y ∧ Gen R (insert z Y) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : E → E, φ = fun n => (R / ‖n‖) • n := ⟨_, rfl⟩
  have nφ : ∀ n, n ≠ 0 → ‖φ n‖ = R := fun n hn => by
    rw [hφ]; simp only
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hR.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hn)]
  have op : IsOpen {n : E | n ≠ 0} := isOpen_ne
  have co : ContinuousOn φ {n : E | n ≠ 0} := by
    rw [hφ]
    exact (continuousOn_const.div continuous_norm.continuousOn fun n hn => norm_ne_zero_iff.2 hn).smul continuousOn_id
  obtain ⟨O, hO⟩ : ∃ O, O = ({n : E | n ≠ 0} ∩ φ ⁻¹' U) ∩ Metric.ball 0 1 := ⟨_, rfl⟩
  have Oop : IsOpen O := by rw [hO]; exact (co.isOpen_inter_preimage op hU).inter Metric.isOpen_ball
  have p0 : p ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact hR)
  have One : O.Nonempty := by
    refine ⟨(1 / (2 * R)) • p, ?_⟩
    have nq : ‖(1 / (2 * R)) • p‖ = 1 / 2 := by
      rw [norm_smul, hp, Real.norm_of_nonneg (by positivity)]; field_simp
    rw [hO]
    refine ⟨⟨smul_ne_zero (by positivity) p0, ?_⟩, by rw [mem_ball_zero_iff, nq]; norm_num⟩
    have : φ ((1 / (2 * R)) • p) = p := by
      rw [hφ]; simp only
      rw [nq, smul_smul, show R / (1 / 2) * (1 / (2 * R)) = 1 by field_simp, one_smul]
    rw [Set.mem_preimage, this]; exact hpU
  -- the bad directions
  obtain ⟨T, hT⟩ : ∃ T, T = (Y ×ˢ Y ×ˢ Y).filter fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : E → ℝ → Set E, Z = fun N c => {n | ‖n‖ < 1 ∧ n ≠ 0 ∧ inner ℝ n N = c * ‖n‖ * ‖N‖} := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set E, B = (⋃ y ∈ Y, Z y 1) ∪ ⋃ q ∈ T, Z (cr (q.2.1 - q.1) (q.2.2 - q.1))
      (dot (cr (q.2.1 - q.1) (q.2.2 - q.1)) q.1 / (R * ‖cr (q.2.1 - q.1) (q.2.2 - q.1)‖)) := ⟨_, rfl⟩
  have memT : ∀ x y w, (x, y, w) ∈ T ↔ (x ∈ Y ∧ y ∈ Y ∧ w ∈ Y) ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w := by
    intro x y w; rw [hT, mem_filter, mem_product, mem_product]
  have ne3 : ∀ x y w, (x, y, w) ∈ T → cr (y - x) (w - x) ≠ 0 := by
    intro x y w h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := (memT x y w).1 h
    exact cr_ne' (G.on x h1) (G.on y h2) (G.on w h3) h4 h5 h6
  have Bnull : volume B = 0 := by
    rw [hB, measure_union_null_iff]
    constructor
    · refine (measure_biUnion_null_iff (countable_toSet _)).2 fun y hy => ?_
      rw [hZ]; exact cone_null (norm_pos_iff.1 (by rw [G.on y hy]; exact hR)) 1
    · refine (measure_biUnion_null_iff (countable_toSet _)).2 ?_
      rintro ⟨x, y, w⟩ h
      rw [hZ]; exact cone_null (ne3 x y w h) _
  obtain ⟨n, hn, hnB⟩ : ∃ n ∈ O, n ∉ B := by
    by_contra hh
    push Not at hh
    exact (Oop.measure_pos volume One).ne' (measure_mono_null hh Bnull)
  rw [hO] at hn
  obtain ⟨⟨n0, hnU⟩, hn1⟩ := hn
  rw [mem_ball_zero_iff] at hn1
  have nn : 0 < ‖n‖ := norm_pos_iff.2 n0
  rw [hB, Set.mem_union, not_or] at hnB
  obtain ⟨b1, b2⟩ := hnB
  have new : φ n ∉ Y := by
    intro h
    refine b1 (Set.mem_iUnion₂.2 ⟨φ n, h, ?_⟩)
    rw [hZ]
    refine ⟨hn1, n0, ?_⟩
    rw [nφ n n0, hφ]; simp only
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have off : ∀ x ∈ Y, ∀ y ∈ Y, ∀ w ∈ Y, x ≠ y → x ≠ w → y ≠ w → above x y w (φ n) ≠ 0 := by
    intro x hx y hy w hw h1 h2 h3 h0
    have hq := (memT x y w).2 ⟨⟨hx, hy, hw⟩, h1, h2, h3⟩
    refine b2 (Set.mem_iUnion₂.2 ⟨(x, y, w), hq, ?_⟩)
    have N0 := norm_pos_iff.2 (ne3 x y w hq)
    rw [hZ]
    refine ⟨hn1, n0, ?_⟩
    simp only
    rw [above_eq] at h0
    have e : dot (cr (y - x) (w - x)) (φ n) = R / ‖n‖ * inner ℝ n (cr (y - x) (w - x)) := by
      rw [hφ]; simp only
      rw [← inner_eq, real_inner_smul_right, real_inner_comm]
    rw [e] at h0
    have e2 : dot (cr (y - x) (w - x)) x = R / ‖n‖ * inner ℝ n (cr (y - x) (w - x)) := by linarith
    rw [e2]; field_simp
  refine ⟨φ n, hnU, nφ n n0, new, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact nφ n n0
    · exact G.on x hx
  · intro x hx y hy w hw z hz a1 a2 a3 a4 a5 a6
    rcases mem_insert.1 hz with hz | hz
    · subst hz
      exact off x (mem_of_mem_insert_of_ne hx a4.symm) y (mem_of_mem_insert_of_ne hy a5.symm) w
        (mem_of_mem_insert_of_ne hw a6.symm) a1 a2 a3
    · rcases mem_insert.1 hx with hx | hx
      · subst hx
        rw [above_last]
        exact neg_ne_zero.2 (off z hz y (mem_of_mem_insert_of_ne hy a1.symm) w (mem_of_mem_insert_of_ne hw a2.symm) a5 a6 a3)
      · rcases mem_insert.1 hy with hy | hy
        · subst hy
          rw [above_mid]
          exact neg_ne_zero.2 (off x hx z hz w (mem_of_mem_insert_of_ne hw a3.symm) a4.symm a2 a6)
        · rcases mem_insert.1 hw with hw | hw
          · subst hw
            rw [above_swap]
            exact neg_ne_zero.2 (off x hx y hy z hz a1 a4.symm a5.symm)
          · exact G.gen x hx y hy w hw z hz a1 a2 a3 a4 a5 a6

/-- General position, and all distances more than 2. -/
def Good (R : ℝ) (Y : Finset E) : Prop := Gen R Y ∧ ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 < ‖y - y'‖

lemma perturb {δ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (X : Finset E) (on : ∀ x ∈ X, ‖x‖ = R)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    ∃ Y : Finset E, Good ((1 + δ) * R) Y ∧ Y.card = X.card ∧ ∀ y ∈ Y, ∃ x ∈ X, ‖y - (1 + δ) • x‖ < δ / 2 := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ⟨⟨by simp, by simp⟩, by simp⟩, rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨Y, ⟨G, hs⟩, hc, hn⟩ := ih (fun x hx => on x (mem_insert_of_mem hx))
      fun x hx y hy => sep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    obtain ⟨z, hz, _, hzY, hG⟩ := gen_insert (by positivity) G (U := Metric.ball ((1 + δ) • a) (δ / 2)) Metric.isOpen_ball
      (p := (1 + δ) • a) (by rw [norm_smul, Real.norm_of_nonneg (by positivity), on a (mem_insert_self a S)])
      (Metric.mem_ball_self (by positivity))
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have far : ∀ y ∈ Y, 2 < ‖y - z‖ := by
      intro y hy
      obtain ⟨x, hx, h1⟩ := hn y hy
      have h2 := sep x (mem_insert_of_mem hx) a (mem_insert_self a S) (by rintro rfl; exact ha hx)
      have h3 : ‖(1 + δ) • x - (1 + δ) • a‖ = (1 + δ) * ‖x - a‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h4 := norm_sub_le_norm_sub_add_norm_sub ((1 + δ) • x) y ((1 + δ) • a)
      have h5 := norm_sub_le_norm_sub_add_norm_sub y z ((1 + δ) • a)
      rw [norm_sub_rev _ y] at h4
      nlinarith
    refine ⟨insert z Y, ⟨hG, ?_⟩, ?_, ?_⟩
    · intro y hy y' hy' hne
      rcases mem_insert.1 hy with rfl | hy1
      · rw [norm_sub_rev]; exact far y' (mem_of_mem_insert_of_ne hy' hne.symm)
      · rcases mem_insert.1 hy' with rfl | hy1'
        · exact far y hy1
        · exact hs y hy1 y' hy1' hne
    · rw [card_insert_of_notMem hzY, card_insert_of_notMem ha, hc]
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨a, mem_insert_self a S, hz⟩
      · obtain ⟨x, hx, h⟩ := hn y hy
        exact ⟨x, mem_insert_of_mem hx, h⟩

lemma fill (hR : 1 ≤ R) {Y₀ : Finset E} (h₀ : Good R Y₀) :
    ∃ Y, Good R Y ∧ Y₀.card ≤ Y.card ∧ ∀ z : E, ‖z‖ = R → ∃ y ∈ Y, ‖y - z‖ ≤ 2 := by
  classical
  let s : Set ℕ := {n | ∃ Y, Good R Y ∧ Y.card = n}
  have bdd : BddAbove s := by
    refine ⟨⌊4 * R ^ 2⌋₊, ?_⟩
    rintro n ⟨Y, hY, rfl⟩
    exact Nat.le_floor (card_four hR hY.1.on fun x hx y hy h => (hY.2 x hx y hy h).le)
  obtain ⟨Y, hY, hc⟩ := Nat.sSup_mem (s := s) ⟨_, Y₀, h₀, rfl⟩ bdd
  refine ⟨Y, hY, by rw [hc]; exact le_csSup bdd ⟨Y₀, h₀, rfl⟩, fun z hz => ?_⟩
  by_contra hn
  push Not at hn
  let V : Set E := ⋂ y ∈ Y, {u | 2 < ‖y - u‖}
  have hV : IsOpen V := isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (by fun_prop)
  have hzV : z ∈ V := Set.mem_iInter₂.2 hn
  obtain ⟨u, huU, _, huY, hG⟩ := gen_insert (by linarith) hY.1 hV hz hzV
  have far : ∀ y ∈ Y, 2 < ‖y - u‖ := fun y hy => Set.mem_iInter₂.1 huU y hy
  have hgood : Good R (insert u Y) := by
    refine ⟨hG, ?_⟩
    intro y hy y' hy' hne
    rcases mem_insert.1 hy with rfl | hy1
    · rw [norm_sub_rev]; exact far y' (mem_of_mem_insert_of_ne hy' hne.symm)
    · rcases mem_insert.1 hy' with rfl | hy1'
      · exact far y hy1
      · exact hY.2 y hy1 y' hy1' hne
  have := le_csSup bdd (show (insert u Y).card ∈ s from ⟨_, hgood, rfl⟩)
  rw [card_insert_of_notMem huY, hc] at this
  omega

lemma good_bound (hR : 2.6 < R) {Y : Finset E} (h : Good R Y) (hf : ∀ z : E, ‖z‖ = R → ∃ y ∈ Y, ‖y - z‖ ≤ 2) :
    (Y.card : ℝ) ≤ bound R := by
  classical
  obtain ⟨G, hs⟩ := h
  have R0 : 0 < R := by linarith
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
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := ((e1.and (ev R 2.6 hR)).and
    (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)).exists
  have l0 : 0 < l := by by_contra hh; push Not at hh; nlinarith
  have inj : Function.Injective fun z : E => l • z := smul_right_injective E l0.ne'
  have ab : ∀ x y w z : E, above (l • x) (l • y) (l • w) (l • z) = l ^ 3 * above x y w z := by
    intro x y w z; simp [above, det]; ring
  have sat : ∀ p : E, ‖p‖ = l * R → ∃ x ∈ Y.image fun z => l • z, ‖x - p‖ < 2 := by
    intro p hp
    obtain ⟨y, hy, h5⟩ := hf (l⁻¹ • p) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg l0.le, hp]; field_simp)
    refine ⟨_, mem_image_of_mem _ hy, ?_⟩
    have e : l • y - p = l • (y - l⁻¹ • p) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg l0.le]
    nlinarith [norm_nonneg (y - l⁻¹ • p)]
  have C : Conf (Y.image fun z => l • z) (l * R) := by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · simp only [forall_mem_image]
      intro x hx
      rw [← norm_sq, norm_smul, Real.norm_of_nonneg l0.le, G.on x hx]
    · simp only [forall_mem_image]
      intro x hx y hy z hz w hw a1 a2 a3 a4 a5 a6
      rw [ab]
      exact mul_ne_zero (by positivity) (G.gen x hx y hy z hz w hw (fun e => a1 (by rw [e])) (fun e => a2 (by rw [e]))
        (fun e => a3 (by rw [e])) (fun e => a4 (by rw [e])) (fun e => a5 (by rw [e])) (fun e => a6 (by rw [e])))
    · intro n hn
      have nn : 0 < ‖n‖ := norm_pos_iff.2 hn
      have r0 : 0 < l * R := by positivity
      obtain ⟨x, hx, h4⟩ := sat ((l * R / ‖n‖) • n) (by
        rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg r0.le, div_mul_cancel₀ _ nn.ne'])
      refine ⟨x, hx, ?_⟩
      have nx : ‖x‖ = l * R := by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        rw [norm_smul, Real.norm_of_nonneg l0.le, G.on y hy]
      have h5 := norm_sub_sq_real x ((l * R / ‖n‖) • n)
      rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg r0.le, div_mul_cancel₀ _ nn.ne', nx, real_inner_smul_right,
        inner_eq, dot_comm] at h5
      by_contra hh
      push Not at hh
      have h6 := mul_nonneg (by positivity : 0 ≤ l * R / ‖n‖) (neg_nonneg.2 hh)
      nlinarith [norm_nonneg (x - (l * R / ‖n‖) • n)]
  have sep : ∀ x ∈ Y.image fun z => l • z, ∀ y ∈ Y.image fun z => l • z, x ≠ y → 2 ≤ ‖x - y‖ := by
    simp only [forall_mem_image]
    intro x hx y hy a1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg l0.le]
    exact h1 x hx y hy fun e => a1 (by rw [e])
  have := C.bound h2 sat sep
  rw [card_image_of_injective _ inj] at this
  exact this.trans (bound_mono (by linarith) (by nlinarith))

/-- **Points on a sphere.** If `N` points on a sphere of radius `R` have distances at least 2, then
`N ≤ 2 π / √3 R² - c R + 3.6` with `c = 3 π (2 - √3) / √69 = 0.304…`. -/
theorem sphere_bound (X : Finset E) (on : ∀ x ∈ X, ‖x‖ = R) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    (X.card : ℝ) ≤ 2 * π / √3 * R ^ 2 - 3 * π * (2 - √3) / √69 * R + 3.6 := by
  change (X.card : ℝ) ≤ bound R
  obtain ⟨g1, g2⟩ := gain_bounds
  obtain ⟨l1, l2⟩ := lead_bounds
  rcases lt_or_ge R 1 with h1 | h1
  · -- at most one point
    have c1 : (X.card : ℝ) ≤ 1 := by
      have : X.card ≤ 1 := card_le_one.2 fun x hx y hy => by
        by_contra hne
        have h2 := sep x hx y hy hne
        have h3 := norm_sub_le x y
        rw [on x hx, on y hy] at h3; linarith
      exact_mod_cast this
    unfold bound
    nlinarith [sq_nonneg R]
  rcases le_or_gt R (2.7 : ℝ) with h2 | h2
  · refine (card_four h1 on sep).trans ?_
    unfold bound; nlinarith
  · have key : ∀ δ : ℝ, 0 < δ → (X.card : ℝ) ≤ bound ((1 + δ) * R) := by
      intro δ hδ
      obtain ⟨Y, hY, hc, _⟩ := perturb hδ (by linarith) X on sep
      obtain ⟨Y', hY', h3, h4⟩ := fill (by nlinarith) hY
      have h5 := good_bound (by nlinarith) hY' h4
      have h6 : (X.card : ℝ) ≤ Y'.card := by rw [← hc]; exact_mod_cast h3
      exact h6.trans h5
    have lim : Tendsto (fun δ : ℝ => bound ((1 + δ) * R)) (𝓝[>] 0) (𝓝 (bound ((1 + 0) * R))) := by
      have : Continuous fun δ : ℝ => bound ((1 + δ) * R) := by unfold bound; fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero, one_mul] at lim
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)

end

end CirclePacking.Sphere
