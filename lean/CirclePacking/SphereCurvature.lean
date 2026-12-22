import CirclePacking.SphereFaces
import CirclePacking.TurningTilt
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Curvature

`curv X v` is `2π` minus the angles of the faces at `v`.

* `curv_eq`: it is `4π` times the probability that `v` is the highest point of `X` in a random direction;
* `curv_total`: so the sum is `4π`, and `card_flags`: there are `2 N - 4` faces;
* `turning`: for any set `C` of points of `X`, the total curvature of `C`, up to multiples of 60 degrees, is at most
  the sum of the misalignments of the faces that `C` cuts, each at its lone corner.
-/

namespace CirclePacking.Sphere

open Real MeasureTheory Finset Turning

noncomputable section

open Classical in
/-- All faces, each with each of its corners as the first one. -/
def flags (X : Finset E) : Finset (E × E × E) := (X ×ˢ X ×ˢ X).filter fun f => Face X f.1 f.2.1 f.2.2

variable {X : Finset E} {R : ℝ}

lemma mem_flags {x y w : E} : (x, y, w) ∈ flags X ↔ Face X x y w := by
  classical
  unfold flags
  simp only [mem_filter, mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.hx, h.hy, h.hw⟩, h⟩⟩

/-- A sum over all faces does not change when the corners are renamed. -/
lemma sum_rot (g : E → E → E → ℝ) : ∑ f ∈ flags X, g f.2.1 f.2.2 f.1 = ∑ f ∈ flags X, g f.1 f.2.1 f.2.2 := by
  refine sum_bij' (fun f _ => (f.2.1, f.2.2, f.1)) (fun f _ => (f.2.2, f.1, f.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, w⟩ h; exact mem_flags.2 (mem_flags.1 h).rot
  · rintro ⟨x, y, w⟩ h; exact mem_flags.2 (mem_flags.1 h).rot.rot
  · rintro ⟨x, y, w⟩ _; rfl
  · rintro ⟨x, y, w⟩ _; rfl
  · rintro ⟨x, y, w⟩ _; rfl

/-- The angle of a face at its first corner. -/
def ang (x y w : E) : ℝ := InnerProductGeometry.angle (y - x) (w - x)

lemma ang_nonneg (x y w : E) : 0 ≤ ang x y w := InnerProductGeometry.angle_nonneg _ _

lemma ang_sum {x y w : E} (h : Face X x y w) : ang x y w + ang y w x + ang w x y = π := by
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi w h.xy.symm
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at this
  unfold ang
  rw [InnerProductGeometry.angle_comm (y - x), InnerProductGeometry.angle_comm (w - y),
    InnerProductGeometry.angle_comm (x - w)]
  linarith

lemma sum_ang : ∑ f ∈ flags X, ang f.1 f.2.1 f.2.2 = π / 3 * (flags X).card := by
  have a1 := sum_rot (X := X) fun x y w => ang x y w
  have a2 := sum_rot (X := X) fun x y w => ang y w x
  have h : ∑ f ∈ flags X, (ang f.1 f.2.1 f.2.2 + ang f.2.1 f.2.2 f.1 + ang f.2.2 f.1 f.2.1) =
      ∑ f ∈ flags X, π := by
    refine sum_congr rfl ?_
    rintro ⟨x, y, w⟩ hf; exact ang_sum (mem_flags.1 hf)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith

/-- The curvature at `v`. -/
def curv (X : Finset E) (v : E) : ℝ := 2 * π - ∑ f ∈ (flags X).filter (fun f => f.1 = v), ang f.1 f.2.1 f.2.2

/-! ### Random directions -/

/-- The directions in which `v` is the highest point. -/
def top (X : Finset E) (v : E) : Set E := {n | ‖n‖ < 1 ∧ ∀ x ∈ X, x ≠ v → dot n x < dot n v}

def bot (X : Finset E) (v : E) : Set E := {n | ‖n‖ < 1 ∧ ∀ x ∈ X, x ≠ v → dot n v < dot n x}

/-- The directions in which a face goes up on one side and down on the other. -/
def ups (f : E × E × E) : Set E :=
  {n | ‖n‖ < 1 ∧ 0 < inner ℝ n (f.2.1 - f.1) ∧ inner ℝ n (f.2.2 - f.1) ≤ 0}

/-- Directions in which two points have the same height. -/
def tie (X : Finset E) : Set E := {n | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dot n x = dot n y}

lemma dot_cont (x : E) : Continuous fun n : E => dot n x := by
  simp only [← inner_eq]; fun_prop

lemma tie_null (X : Finset E) : volume (tie X) = 0 := by
  have : tie X = ⋃ q ∈ (X ×ˢ X).filter (fun q => q.1 ≠ q.2), {n : E | inner ℝ (q.1 - q.2) n = 0} := by
    ext n
    simp only [tie, Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_product, exists_prop, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      exact ⟨x, y, ⟨⟨hx, hy⟩, h1⟩, by rw [inner_eq, sub_dot, dot_comm x, dot_comm y, h2, sub_self]⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, h1⟩, h2⟩
      exact ⟨x, hx, y, hy, h1, by rw [inner_eq, sub_dot, dot_comm x, dot_comm y] at h2; linarith⟩
  rw [this]
  refine (measure_biUnion_null_iff (countable_toSet _)).2 ?_
  rintro ⟨x, y⟩ h
  have hne : x - y ≠ 0 := sub_ne_zero.2 (mem_filter.1 h).2
  have e : {n : E | inner ℝ (x - y) n = 0} = ((LinearMap.ker (innerₛₗ ℝ (x - y)) : Submodule ℝ E) : Set E) := by
    ext n; rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker]; rfl
  simp only [e]
  refine Measure.addHaar_submodule _ _ fun h0 => hne ?_
  have : x - y ∈ LinearMap.ker (innerₛₗ ℝ (x - y)) := by rw [h0]; trivial
  rw [LinearMap.mem_ker] at this
  exact inner_self_eq_zero.1 this

lemma ball_fin {S : Set E} (h : ∀ n ∈ S, ‖n‖ < 1) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne
    (measure_mono fun n hn => mem_ball_zero_iff.2 (h n hn))

lemma ball_real : volume.real (Metric.ball (0 : E) 1) = 4 * π / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]; simp
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

lemma meas_norm : MeasurableSet {n : E | ‖n‖ < 1} := measurableSet_lt (by fun_prop) measurable_const

lemma top_meas (X : Finset E) (v : E) : MeasurableSet (top X v) := by
  have : top X v = {n : E | ‖n‖ < 1} ∩ ⋂ x ∈ X, ⋂ _ : x ≠ v, {n | dot n x < dot n v} := by
    ext n; simp [top]
  rw [this]
  exact meas_norm.inter (Finset.measurableSet_biInter _ fun x _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (dot_cont x).measurable (dot_cont v).measurable)

lemma bot_meas (X : Finset E) (v : E) : MeasurableSet (bot X v) := by
  have : bot X v = {n : E | ‖n‖ < 1} ∩ ⋂ x ∈ X, ⋂ _ : x ≠ v, {n | dot n v < dot n x} := by
    ext n; simp [bot]
  rw [this]
  exact meas_norm.inter (Finset.measurableSet_biInter _ fun x _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (dot_cont v).measurable (dot_cont x).measurable)

lemma ups_meas (f : E × E × E) : MeasurableSet (ups f) := by
  have h1 : Measurable fun n : E => (inner ℝ n (f.2.1 - f.1) : ℝ) := by fun_prop
  have h2 : Measurable fun n : E => (inner ℝ n (f.2.2 - f.1) : ℝ) := by fun_prop
  exact meas_norm.inter ((measurableSet_lt measurable_const h1).inter (measurableSet_le h2 measurable_const))

lemma bot_vol (X : Finset E) (v : E) : volume.real (bot X v) = volume.real (top X v) := by
  have h := (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage (top_meas X v).nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← h]
  congr 2; ext n
  have e : ∀ x, dot (-n) x = -dot n x := by intro x; simp [dot]; ring
  simp [top, bot, e]

lemma ind_int {S : Set E} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (S.indicator fun _ => (1 : ℝ)) ∧ ∫ n, S.indicator (fun _ => (1 : ℝ)) n = volume.real S :=
  ⟨(integrable_indicator_iff hS).2 (integrableOn_const hf), by
    rw [integral_indicator hS]; simp⟩

lemma ups_vol {x y w : E} (h : Face X x y w) : volume.real (ups (x, y, w)) = 2 / 3 * ang x y w := by
  have := opposite_vol (sub_ne_zero.2 h.xy.symm) (sub_ne_zero.2 h.xw.symm)
  rw [measureReal_def]
  change (volume (ups (x, y, w))).toReal = _
  unfold ups
  rw [this, ENNReal.toReal_ofReal (by have := ang_nonneg x y w; unfold ang at this; positivity)]; rfl

/-- **Curvature as a probability.** -/
theorem curv_eq (C : Conf X R) {v : E} (hv : v ∈ X) : curv X v = 3 * volume.real (top X v) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = (flags X).filter (fun f => f.1 = v) := ⟨_, rfl⟩
  have memF : ∀ f, f ∈ F ↔ f ∈ flags X ∧ f.1 = v := by intro f; rw [hF]; exact mem_filter
  have ftop : volume (top X v) ≠ ⊤ := ball_fin fun n hn => hn.1
  have fbot : volume (bot X v) ≠ ⊤ := ball_fin fun n hn => hn.1
  have fups : ∀ f, volume (ups f) ≠ ⊤ := fun f => ball_fin fun n hn => hn.1
  have i1 := ind_int (top_meas X v) ftop
  have i2 := ind_int (bot_meas X v) fbot
  have i3 := fun f => ind_int (ups_meas f) (fups f)
  have ib := ind_int (S := Metric.ball (0 : E) 1) measurableSet_ball measure_ball_lt_top.ne
  have key : (Metric.ball (0 : E) 1).indicator (fun _ => (1 : ℝ)) =ᵐ[volume] fun n =>
      (top X v).indicator (fun _ => (1 : ℝ)) n + (bot X v).indicator (fun _ => (1 : ℝ)) n +
        ∑ f ∈ F, (ups f).indicator (fun _ => (1 : ℝ)) n := by
    have : ∀ᵐ n : E, n ∉ tie X := by rw [ae_iff]; simpa using tie_null X
    filter_upwards [this] with n hn
    have hn' : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dot n x ≠ dot n y := fun x hx y hy hxy h => hn ⟨x, hx, y, hy, hxy, h⟩
    by_cases hb : ‖n‖ < 1
    swap
    · have z : ∀ S : Set E, (∀ n ∈ S, ‖n‖ < 1) → S.indicator (fun _ => (1 : ℝ)) n = 0 := fun S hS =>
        Set.indicator_of_notMem (fun h => hb (hS n h)) _
      rw [z _ fun n hn => mem_ball_zero_iff.1 hn, z (top X v) fun n hn => hn.1, z (bot X v) fun n hn => hn.1,
        sum_eq_zero fun f _ => z (ups f) fun n hn => hn.1]
      ring
    rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hb)]
    have up_iff : ∀ x y, Face X v x y → (n ∈ ups (v, x, y) ↔ Up n v x y) := by
      intro x y h
      have hy := hn' y h.hw v h.hx h.xw.symm
      simp only [ups, Set.mem_ofPred_eq, hb, true_and, inner_eq, Up]
      refine and_congr_right fun _ => ?_
      rw [dot_sub]
      constructor
      · intro h; exact lt_of_le_of_ne h (sub_ne_zero.2 hy)
      · exact le_of_lt
    by_cases hi : ∃ x ∈ X, dot n v < dot n x
    · have nt : n ∉ top X v := by
        rintro ⟨_, h⟩
        obtain ⟨x, hx, h1⟩ := hi
        have := h x hx (by rintro rfl; exact lt_irrefl _ h1)
        linarith
      rw [Set.indicator_of_notMem nt]
      by_cases lo : ∃ y ∈ X, dot n y < dot n v
      · have nb : n ∉ bot X v := by
          rintro ⟨_, h⟩
          obtain ⟨x, hx, h1⟩ := lo
          have := h x hx (by rintro rfl; exact lt_irrefl _ h1)
          linarith
        obtain ⟨x, y, h1, h2⟩ := up_exists C hn' hv hi lo
        rw [Set.indicator_of_notMem nb, sum_eq_single (v, x, y)]
        · rw [Set.indicator_of_mem ((up_iff x y h1).2 h2)]; norm_num
        · rintro ⟨v', x', y'⟩ hf hne
          obtain ⟨hf1, hf2⟩ := (memF _).1 hf
          simp only at hf2; subst hf2
          have h3 := mem_flags.1 hf1
          refine Set.indicator_of_notMem (fun h => hne ?_) _
          obtain ⟨e1, e2⟩ := up_unique h1 h3 h2 ((up_iff x' y' h3).1 h)
          rw [e1, e2]
        · intro h; exact absurd ((memF _).2 ⟨mem_flags.2 h1, rfl⟩) h
      · have nb : n ∈ bot X v := by
          refine ⟨hb, fun x hx hxv => ?_⟩
          by_contra hh
          push Not at hh
          exact lo ⟨x, hx, lt_of_le_of_ne hh (hn' x hx v hv hxv)⟩
        rw [Set.indicator_of_mem nb, sum_eq_zero]
        · norm_num
        · rintro ⟨v', x', y'⟩ hf
          obtain ⟨hf1, hf2⟩ := (memF _).1 hf
          simp only at hf2; subst hf2
          have h3 := mem_flags.1 hf1
          refine Set.indicator_of_notMem (fun h => lo ⟨y', h3.hw, ?_⟩) _
          have := ((up_iff x' y' h3).1 h).2
          rw [dot_sub] at this; linarith
    · have nt : n ∈ top X v := by
        refine ⟨hb, fun x hx hxv => ?_⟩
        by_contra hh
        push Not at hh
        exact hi ⟨x, hx, lt_of_le_of_ne hh (hn' x hx v hv hxv).symm⟩
      have nb : n ∉ bot X v := by
        rintro ⟨_, h⟩
        obtain ⟨x, hx, h1⟩ := C.inside v (by
          rintro rfl
          have := C.round 0 hv
          have h0 : dot (0 : E) 0 = 0 := by simp [dot]
          rw [h0] at this; exact (pow_pos C.R0 2).ne this)
        obtain ⟨z, hz, h2⟩ := C.inside (-v) (neg_ne_zero.2 (by rintro rfl; simp [dot] at h1))
        have hzv : z ≠ v := by
          rintro rfl
          have : dot (-z) z = -dot z z := by simp [dot]; ring
          rw [this, C.round z hv] at h2
          nlinarith [pow_pos C.R0 2]
        have a := h z hz hzv
        have b := nt.2 z hz hzv
        linarith
      rw [Set.indicator_of_mem nt, Set.indicator_of_notMem nb, sum_eq_zero]
      · norm_num
      · rintro ⟨v', x', y'⟩ hf
        obtain ⟨hf1, hf2⟩ := (memF _).1 hf
        simp only at hf2; subst hf2
        have h3 := mem_flags.1 hf1
        refine Set.indicator_of_notMem (fun h => hi ⟨x', h3.hy, ?_⟩) _
        have := ((up_iff x' y' h3).1 h).1
        rw [dot_sub] at this; linarith
  have int := integral_congr_ae key
  have i12 : Integrable fun n => (top X v).indicator (fun _ => (1 : ℝ)) n + (bot X v).indicator (fun _ => (1 : ℝ)) n :=
    i1.1.add i2.1
  rw [ib.2, ball_real, integral_add i12 (integrable_finsetSum _ fun f _ => (i3 f).1),
    integral_add i1.1 i2.1, integral_finsetSum _ fun f _ => (i3 f).1, i1.2, i2.2, bot_vol] at int
  have s : ∑ f ∈ F, ∫ n, (ups f).indicator (fun _ => (1 : ℝ)) n = 2 / 3 * ∑ f ∈ F, ang f.1 f.2.1 f.2.2 := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    rintro ⟨x, y, w⟩ hf
    rw [(i3 _).2]; exact ups_vol (mem_flags.1 ((memF _).1 hf).1)
  rw [s] at int
  unfold curv; rw [← hF]; linarith

lemma Conf.nonempty (C : Conf X R) : X.Nonempty := by
  obtain ⟨n, hn⟩ : ∃ n : E, n ≠ 0 := exists_ne 0
  obtain ⟨x, hx, _⟩ := C.inside n hn
  exact ⟨x, hx⟩

lemma top_disj (X : Finset E) {S : Finset E} (hS : S ⊆ X) : (S : Set E).PairwiseDisjoint (top X) := by
  intro v hv w hw hvw
  rw [Function.onFun, Set.disjoint_left]
  rintro n ⟨_, h1⟩ ⟨_, h2⟩
  have a := h1 w (hS hw) hvw.symm
  have b := h2 v (hS hv) hvw
  linarith

/-- Tops of different points do not overlap. -/
lemma top_sum_le {S : Finset E} (hS : S ⊆ X) {D : Set E} (hD : ∀ v ∈ S, top X v ⊆ D) (hf : volume D ≠ ⊤) :
    ∑ v ∈ S, volume.real (top X v) ≤ volume.real D := by
  rw [← measureReal_biUnion_finset (top_disj X hS) (fun v _ => top_meas X v)
    (fun v _ => ball_fin fun n hn => hn.1)]
  exact measureReal_mono (Set.iUnion₂_subset hD) hf

lemma top_total (hX : X.Nonempty) : ∑ v ∈ X, volume.real (top X v) = 4 * π / 3 := by
  rw [← measureReal_biUnion_finset (top_disj X subset_rfl) (fun v _ => top_meas X v)
    (fun v _ => ball_fin fun n hn => hn.1), ← ball_real]
  refine measureReal_congr ?_
  have : ∀ᵐ n : E, n ∉ tie X := by rw [ae_iff]; simpa using tie_null X
  filter_upwards [this] with n hn
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, _, hv⟩ := Set.mem_iUnion₂.1 h
    exact mem_ball_zero_iff.2 hv.1
  · obtain ⟨v, hv, best⟩ := exists_max_image X (fun x => dot n x) hX
    refine Set.mem_iUnion₂.2 ⟨v, hv, mem_ball_zero_iff.1 h, fun x hx hxv => ?_⟩
    exact lt_of_le_of_ne (best x hx) fun e => hn ⟨x, hx, v, hv, hxv, e⟩

theorem curv_total (C : Conf X R) : ∑ v ∈ X, curv X v = 4 * π := by
  rw [sum_congr rfl fun v hv => curv_eq C hv, ← mul_sum, top_total C.nonempty]; ring

/-- A sum over the faces at the points of `S`. -/
lemma sum_fiber (g : E × E × E → ℝ) (S : Finset E) :
    ∑ v ∈ S, ∑ f ∈ (flags X).filter (fun f => f.1 = v), g f = ∑ f ∈ flags X, if f.1 ∈ S then g f else 0 := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_ite_eq]

/-- **The number of faces.** Each face is counted three times. -/
theorem card_flags (C : Conf X R) : ((flags X).card : ℝ) = 6 * X.card - 12 := by
  have h := curv_total C
  unfold curv at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_fiber] at h
  have e : (∑ f ∈ flags X, if f.1 ∈ X then ang f.1 f.2.1 f.2.2 else 0) = ∑ f ∈ flags X, ang f.1 f.2.1 f.2.2 := by
    refine sum_congr rfl ?_
    rintro ⟨x, y, w⟩ hf
    rw [if_pos (mem_flags.1 hf).hx]
  rw [e, sum_ang] at h
  have hp := pi_pos
  have : π * ((flags X).card - (6 * X.card - 12)) = 0 := by linear_combination (-3) * h
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp.ne'
  · linarith

/-! ### Turning -/

/-- The first corner of a face is alone on its side of `S`. -/
def Lone (S : Finset E) (x y w : E) : Prop := (x ∈ S ∧ y ∉ S ∧ w ∉ S) ∨ (x ∉ S ∧ y ∈ S ∧ w ∈ S)

lemma d6_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) : d6 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, d6 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; have := d6_le_abs 0; rwa [abs_zero] at this
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (d6_add _ _).trans (by linarith)

open Classical in
/-- **Turning around a set of points.** -/
theorem turning (S : Finset E) :
    d6 (∑ v ∈ S, curv X v) ≤ ∑ f ∈ flags X, if Lone S f.1 f.2.1 f.2.2 then d6 (ang f.1 f.2.1 f.2.2) else 0 := by
  -- the angle at the lone corner, with a sign
  obtain ⟨σ, hσ⟩ : ∃ σ : E → E → E → ℝ, σ = fun x y w => if x ∈ S ∧ y ∉ S ∧ w ∉ S then ang x y w else
    if x ∉ S ∧ y ∈ S ∧ w ∈ S then -ang x y w else 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : E → E → E → ℤ, k = fun x y w =>
    if (x ∈ S ∧ y ∈ S) ∨ (y ∈ S ∧ w ∈ S) ∨ (w ∈ S ∧ x ∈ S) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : E → E → E → ℝ, α = fun x y w => if x ∈ S then ang x y w else 0 := ⟨_, rfl⟩
  have pt : ∑ f ∈ flags X, (α f.1 f.2.1 f.2.2 + α f.2.1 f.2.2 f.1 + α f.2.2 f.1 f.2.1) =
      ∑ f ∈ flags X, (σ f.1 f.2.1 f.2.2 + σ f.2.1 f.2.2 f.1 + σ f.2.2 f.1 f.2.1 + π * (k f.1 f.2.1 f.2.2 : ℝ)) := by
    refine sum_congr rfl ?_
    rintro ⟨x, y, w⟩ hf
    have := ang_sum (mem_flags.1 hf)
    rw [hα, hσ, hk]
    by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> by_cases h3 : w ∈ S <;> simp [h1, h2, h3] <;> linarith
  have a1 := sum_rot (X := X) α
  have a2 := sum_rot (X := X) fun x y w => α y w x
  have b1 := sum_rot (X := X) σ
  have b2 := sum_rot (X := X) fun x y w => σ y w x
  simp only [sum_add_distrib] at pt
  rw [← mul_sum, ← Int.cast_sum] at pt
  have e : ∑ v ∈ S, curv X v = -(∑ f ∈ flags X, σ f.1 f.2.1 f.2.2) +
      ((6 * S.card - ∑ f ∈ flags X, k f.1 f.2.1 f.2.2 : ℤ) : ℝ) * (π / 3) := by
    unfold curv
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_fiber]
    have : (∑ f ∈ flags X, if f.1 ∈ S then ang f.1 f.2.1 f.2.2 else 0) = ∑ f ∈ flags X, α f.1 f.2.1 f.2.2 := by rw [hα]
    rw [this]; push_cast; push_cast at pt; linarith
  rw [e, d6_shift, d6_neg]
  refine (d6_sum _ _).trans (sum_le_sum fun f _ => ?_)
  rw [hσ]; simp only
  have z : d6 0 = 0 := le_antisymm (by simpa using d6_le_abs 0) (d6_nonneg 0)
  by_cases h1 : f.1 ∈ S ∧ f.2.1 ∉ S ∧ f.2.2 ∉ S
  · rw [if_pos h1, if_pos (show Lone S f.1 f.2.1 f.2.2 from Or.inl h1)]
  · by_cases h3 : f.1 ∉ S ∧ f.2.1 ∈ S ∧ f.2.2 ∈ S
    · rw [if_neg h1, if_pos h3, if_pos (show Lone S f.1 f.2.1 f.2.2 from Or.inr h3), d6_neg]
    · rw [if_neg h1, if_neg h3, if_neg (show ¬Lone S f.1 f.2.1 f.2.2 from not_or.2 ⟨h1, h3⟩), z]

end

end CirclePacking.Sphere
