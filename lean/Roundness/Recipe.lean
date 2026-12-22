import Mathlib

/-!
# The recipe: when each part of the path moves, and its exact integrals

Everything is a polynomial on a few pieces of `[0, 1]`. The integrals are exact fractions.
The long coefficient lists were produced by a script and are verified here by `ring`.
-/

open Set MeasureTheory

namespace Roundness

/-! ### Functions with a derivative that can be integrated back -/

/-- `h` is the integral of `h'`, and `h'` and its square are integrable. -/
structure Clock (h h' : ℝ → ℝ) : Prop where
  int : ∀ s t, IntervalIntegrable h' volume s t
  sq : ∀ s t, IntervalIntegrable (fun x => h' x ^ 2) volume s t
  ftc : ∀ s t, ∫ x in s..t, h' x = h t - h s

theorem Clock.of_cont {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
    Clock h h' where
  int s t := hc.intervalIntegrable s t
  sq s t := (hc.pow 2).intervalIntegrable s t
  ftc s t := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable s t)

/-- Cauchy-Schwarz for one function. -/
theorem Clock.energy {h h' : ℝ → ℝ} (H : Clock h h') {s t : ℝ} (hst : s ≤ t) :
    (h t - h s) ^ 2 ≤ (t - s) * ∫ x in s..t, h' x ^ 2 := by
  rcases eq_or_lt_of_le hst with e | e
  · simp [e]
  have pos : 0 < t - s := by linarith
  set m := (h t - h s) / (t - s) with hm
  have h1 : 0 ≤ ∫ x in s..t, (h' x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun x _ => sq_nonneg _
  have h2 : ∫ x in s..t, (h' x - m) ^ 2
      = (∫ x in s..t, h' x ^ 2) - 2 * m * (h t - h s) + m ^ 2 * (t - s) := by
    have e1 : ∀ x, (h' x - m) ^ 2 = h' x ^ 2 - 2 * m * h' x + m ^ 2 := fun x => by ring
    simp only [e1]
    rw [intervalIntegral.integral_add ((H.sq s t).sub ((H.int s t).const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (H.sq s t) ((H.int s t).const_mul _),
      intervalIntegral.integral_const_mul, H.ftc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : m * (t - s) = h t - h s := by rw [hm]; field_simp
  rw [h2] at h1
  have h4 := mul_nonneg pos.le h1
  nlinarith

theorem hasDerivAt_sqpos (x : ℝ) : HasDerivAt (fun s : ℝ => (max s 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [max_eq_right (le_of_lt (mem_Iio.1 hs))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine HasDerivWithinAt.congr (f := fun _ => (0 : ℝ)) ?_ ?_ (by simp)
      · simpa using hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)
      · intro s hs
        simp [max_eq_right (mem_Iic.1 hs)]
    · refine HasDerivWithinAt.congr (f := fun s : ℝ => s ^ 2) ?_ ?_ (by simp)
      · simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
      · intro s hs
        simp [max_eq_left (mem_Ici.1 hs)]
  · have e : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[nhds x] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [max_eq_left (le_of_lt (mem_Ioi.1 hs))]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq e

/-! ### The recipe -/

/-- The basic clock: `2 t²` up to one half, then `1 - 2 (1 - t)²`. -/
noncomputable def ph (t : ℝ) : ℝ := 2 * t ^ 2 - 4 * (max (t - 1 / 2) 0) ^ 2
noncomputable def dph (t : ℝ) : ℝ := 4 * t - 8 * max (t - 1 / 2) 0

noncomputable def bf (d x : ℝ) : ℝ := (1 - x) * (1 + d * x * (1 / 2 + d / 2 - d * x / 3))
noncomputable def dbf (d x : ℝ) : ℝ :=
  -(1 + d * x * (1 / 2 + d / 2 - d * x / 3)) + (1 - x) * (d * (1 / 2 + d / 2) - 2 * d ^ 2 * x / 3)

/-- How the positive part of `p` fades out. -/
noncomputable def ff (d t : ℝ) : ℝ := bf d (ph t)
noncomputable def dff (d t : ℝ) : ℝ := dbf d (ph t) * dph t
/-- How the positive part of `q` fades in. -/
noncomputable def gg (d t : ℝ) : ℝ := bf d (1 - ph t)
noncomputable def dgg (d t : ℝ) : ℝ := -(dbf d (1 - ph t) * dph t)

/-- How new negative parts appear (late). -/
noncomputable def rr (t : ℝ) : ℝ := (max ((t - 3 / 10) * (10 / 7)) 0) ^ 2
noncomputable def drr (t : ℝ) : ℝ := 2 * max ((t - 3 / 10) * (10 / 7)) 0 * (10 / 7)

/-- How negative parts that stay negative change. -/
noncomputable def ps (t : ℝ) : ℝ := 1 - (1 - ph t) ^ 2
noncomputable def dps (t : ℝ) : ℝ := 2 * (1 - ph t) * dph t

noncomputable def aa (t : ℝ) : ℝ := 11 / 6 * (1 - t) - (1 - t) ^ 3 / 2
/-- The lift in the unused direction. -/
noncomputable def kk (t : ℝ) : ℝ := aa t * max ((t - 3 / 10) * (10 / 7)) 0
noncomputable def kpoly (t : ℝ) : ℝ :=
  (-(11 / 6) + 3 * (1 - t) ^ 2 / 2) * ((t - 3 / 10) * (10 / 7)) + aa t * (10 / 7)
noncomputable def dkk (t : ℝ) : ℝ := (Ici (3 / 10 : ℝ)).indicator kpoly t

theorem hasDerivAt_ph (t : ℝ) : HasDerivAt ph (dph t) t := by
  have h1 := (hasDerivAt_sqpos (t - 1 / 2)).comp t ((hasDerivAt_id t).sub_const (1 / 2))
  have h2 := ((hasDerivAt_pow 2 t).const_mul 2).sub (h1.const_mul 4)
  refine (h2.congr_deriv ?_)
  simp only [dph]
  norm_num
  ring

theorem hasDerivAt_bf (d x : ℝ) : HasDerivAt (bf d) (dbf d x) x := by
  have h1 := (hasDerivAt_id x).const_sub 1
  have h2 := ((((hasDerivAt_id x).const_mul (d / 3)).const_sub (1 / 2 + d / 2)))
  have h3 := ((((hasDerivAt_id x).const_mul d).mul h2).const_add 1)
  refine ((h1.mul h3).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp only [dbf, id, Pi.mul_apply]
    ring
  · intro y
    simp only [bf, id, Pi.mul_apply]
    ring

theorem hasDerivAt_ff (d t : ℝ) : HasDerivAt (ff d) (dff d t) t :=
  (hasDerivAt_bf d (ph t)).comp t (hasDerivAt_ph t)

theorem hasDerivAt_gg (d t : ℝ) : HasDerivAt (gg d) (dgg d t) t := by
  refine ((hasDerivAt_bf d (1 - ph t)).comp t ((hasDerivAt_ph t).const_sub 1)).congr_deriv ?_
  simp only [dgg]
  ring

theorem hasDerivAt_rr (t : ℝ) : HasDerivAt rr (drr t) t := by
  have h1 := (((hasDerivAt_id t).sub_const (3 / 10)).mul_const (10 / 7))
  refine ((hasDerivAt_sqpos ((t - 3 / 10) * (10 / 7))).comp t h1).congr_deriv ?_
  simp only [drr]
  ring

theorem hasDerivAt_ps (t : ℝ) : HasDerivAt ps (dps t) t := by
  refine ((((hasDerivAt_ph t).const_sub 1).pow 2).const_sub 1).congr_deriv ?_
  simp only [dps]
  norm_num

theorem continuous_dph : Continuous dph := by unfold dph; fun_prop
theorem continuous_ph : Continuous ph := by unfold ph; fun_prop
theorem continuous_dff (d : ℝ) : Continuous (dff d) := by unfold dff dbf dph ph; fun_prop
theorem continuous_dgg (d : ℝ) : Continuous (dgg d) := by unfold dgg dbf dph ph; fun_prop
theorem continuous_drr : Continuous drr := by unfold drr; fun_prop
theorem continuous_dps : Continuous dps := by unfold dps dph ph; fun_prop
theorem continuous_kk : Continuous kk := by unfold kk aa; fun_prop
theorem continuous_kpoly : Continuous kpoly := by unfold kpoly aa; fun_prop

theorem clock_kk : Clock kk dkk := by
  have hint : ∀ s t, IntervalIntegrable dkk volume s t := fun s t =>
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1
      (continuous_kpoly.intervalIntegrable s t)).indicator measurableSet_Ici)
  refine ⟨hint, fun s t => ?_, fun s t => ?_⟩
  · have e : (fun x => dkk x ^ 2) = (Ici (3 / 10 : ℝ)).indicator fun x => kpoly x ^ 2 := by
      funext x
      by_cases h : x ∈ Ici (3 / 10 : ℝ)
      · simp [dkk, indicator_of_mem h]
      · simp [dkk, indicator_of_notMem h]
    rw [e]
    exact intervalIntegrable_iff.2 ((intervalIntegrable_iff.1
      ((continuous_kpoly.pow 2).intervalIntegrable s t)).indicator measurableSet_Ici)
  · refine intervalIntegral.integral_eq_sub_of_hasDeriv_right continuous_kk.continuousOn
      (fun x _ => ?_) (hint s t)
    by_cases h : x ∈ Ici (3 / 10 : ℝ)
    · have hx : 3 / 10 ≤ x := h
      rw [dkk, indicator_of_mem h]
      have hd : HasDerivAt (fun y : ℝ => aa y * ((y - 3 / 10) * (10 / 7))) (kpoly x) x := by
        have h1 := (hasDerivAt_id x).const_sub 1
        have h2 := (h1.const_mul (11 / 6)).sub ((h1.pow 3).div_const 2)
        have h3 := (((hasDerivAt_id x).sub_const (3 / 10)).mul_const (10 / 7))
        refine (h2.mul h3).congr_deriv ?_
        simp only [kpoly, aa, id, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
        ring
      refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · have : x < y := hy
        rw [kk, max_eq_left (by linarith)]
      · rw [kk, max_eq_left (by linarith)]
    · have hx : x < 3 / 10 := not_le.1 h
      rw [dkk, indicator_of_notMem h]
      refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds hx] with y hy
      have : y < 3 / 10 := hy
      rw [kk, max_eq_right (by linarith), mul_zero]

/-! ### Exact integrals -/

/-- A polynomial of degree ten. -/
noncomputable def poly10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 t : ℝ) : ℝ :=
  c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7 +
    c8 * t ^ 8 + c9 * t ^ 9 + c10 * t ^ 10

theorem int_poly10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 a b : ℝ) :
    ∫ t in a..b, poly10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 t =
      poly10 0 c0 (c1 / 2) (c2 / 3) (c3 / 4) (c4 / 5) (c5 / 6) (c6 / 7) (c7 / 8) (c8 / 9) (c9 / 10) b
        + c10 / 11 * b ^ 11 -
      (poly10 0 c0 (c1 / 2) (c2 / 3) (c3 / 4) (c4 / 5) (c5 / 6) (c6 / 7) (c7 / 8) (c8 / 9) (c9 / 10) a
        + c10 / 11 * a ^ 11) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
    poly10 0 c0 (c1 / 2) (c2 / 3) (c3 / 4) (c4 / 5) (c5 / 6) (c6 / 7) (c7 / 8) (c8 / 9) (c9 / 10) t
        + c10 / 11 * t ^ 11) (fun t _ => ?_) ?_
  · have p := fun n : ℕ => hasDerivAt_pow n t
    have h := (((((((((((hasDerivAt_const t (0 : ℝ)).add ((hasDerivAt_id t).const_mul c0)).add
      ((p 2).const_mul (c1 / 2))).add ((p 3).const_mul (c2 / 3))).add
      ((p 4).const_mul (c3 / 4))).add ((p 5).const_mul (c4 / 5))).add
      ((p 6).const_mul (c5 / 6))).add ((p 7).const_mul (c6 / 7))).add
      ((p 8).const_mul (c7 / 8))).add ((p 9).const_mul (c8 / 9))).add
      ((p 10).const_mul (c9 / 10))).add ((p 11).const_mul (c10 / 11))
    refine h.congr_deriv ?_
    simp only [poly10]
    norm_num
    ring
  · unfold poly10
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem left_half {t : ℝ} (h : t ≤ 1 / 2) : max (t - 1 / 2) 0 = 0 := max_eq_right (by linarith)
theorem right_half {t : ℝ} (h : 1 / 2 ≤ t) : max (t - 1 / 2) 0 = t - 1 / 2 :=
  max_eq_left (by linarith)
theorem late {t : ℝ} (h : 3 / 10 ≤ t) :
    max ((t - 3 / 10) * (10 / 7)) 0 = (t - 3 / 10) * (10 / 7) := max_eq_left (by linarith)
theorem early {t : ℝ} (h : t ≤ 3 / 10) : max ((t - 3 / 10) * (10 / 7)) 0 = 0 :=
  max_eq_right (by linarith)

theorem ff_1 (d : ℝ) : ∫ t in (0 : ℝ)..(1 / 2), dff d t ^ 2 = ∫ t in (0 : ℝ)..(1 / 2), poly10
    (0) (0) ((16)+(-16) * d ^ 1+(-12) * d ^ 2+(8) * d ^ 3+(4) * d ^ 4) (0) ((64) * d ^ 1+(224/3) * d ^ 2+(-256/3) * d ^ 3+(-160/3) * d ^ 4) (0) ((-64) * d ^ 2+(832/3) * d ^ 3+(2176/9) * d ^ 4) (0) ((-256) * d ^ 3+(-1280/3) * d ^ 4) (0) ((256) * d ^ 4) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dbf, dph, ph, left_half ht.2, poly10]
  ring

theorem ff_2 (d : ℝ) : ∫ t in (1 / 2 : ℝ)..(1), dff d t ^ 2 = ∫ t in (1 / 2 : ℝ)..(1), poly10
    ((16)+(-48) * d ^ 1+(-196/3) * d ^ 2+(152) * d ^ 3+(1444/9) * d ^ 4) ((-32)+(224) * d ^ 1+(408) * d ^ 2+(-4240/3) * d ^ 3+(-16264/9) * d ^ 4) ((16)+(-368) * d ^ 1+(-3044/3) * d ^ 2+(16712/3) * d ^ 3+(80452/9) * d ^ 4) ((256) * d ^ 1+(3968/3) * d ^ 2+(-36608/3) * d ^ 3+(-231040/9) * d ^ 4) ((-64) * d ^ 1+(-2912/3) * d ^ 2+(16320) * d ^ 3+(428192/9) * d ^ 4) ((384) * d ^ 2+(-13696) * d ^ 3+(-59648) * d ^ 4) ((-64) * d ^ 2+(21184/3) * d ^ 3+(462208/9) * d ^ 4) ((-2048) * d ^ 3+(-90112/3) * d ^ 4) ((256) * d ^ 3+(34304/3) * d ^ 4) ((-2560) * d ^ 4) ((256) * d ^ 4) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dbf, dph, ph, right_half ht.1, poly10]
  ring

theorem fg_1 (d : ℝ) : ∫ t in (0 : ℝ)..(1 / 2), dff d t * dgg d t = ∫ t in (0 : ℝ)..(1 / 2), poly10
    (0) (0) ((-16)+(28/3) * d ^ 2+(16/3) * d ^ 3+(4/3) * d ^ 4) (0) ((-96) * d ^ 2+(-128/3) * d ^ 3+(-32/9) * d ^ 4) (0) ((192) * d ^ 2+(256/3) * d ^ 3+(-512/9) * d ^ 4) (0) ((256) * d ^ 4) (0) ((-256) * d ^ 4) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dgg, dbf, dph, ph, left_half ht.2, poly10]
  ring

theorem fg_2 (d : ℝ) : ∫ t in (1 / 2 : ℝ)..(1), dff d t * dgg d t = ∫ t in (1 / 2 : ℝ)..(1), poly10
    ((-16)+(316/3) * d ^ 2+(48) * d ^ 3+(-532/9) * d ^ 4) ((32)+(-2360/3) * d ^ 2+(-352) * d ^ 3+(7784/9) * d ^ 4) ((-16)+(6940/3) * d ^ 2+(3088/3) * d ^ 3+(-15676/3) * d ^ 4) ((-3456) * d ^ 2+(-1536) * d ^ 3+(17536) * d ^ 4) ((2784) * d ^ 2+(3712/3) * d ^ 3+(-330272/9) * d ^ 4) ((-1152) * d ^ 2+(-512) * d ^ 3+(151552/3) * d ^ 4) ((192) * d ^ 2+(256/3) * d ^ 3+(-419840/9) * d ^ 4) ((28672) * d ^ 4) ((-11264) * d ^ 4) ((2560) * d ^ 4) ((-256) * d ^ 4) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dgg, dbf, dph, ph, right_half ht.1, poly10]
  ring

theorem fr_1 (d : ℝ) : ∫ t in (3 / 10 : ℝ)..(1 / 2), dff d t * drr t = ∫ t in (3 / 10 : ℝ)..(1 / 2), poly10
    (0) ((240/49)+(-120/49) * d ^ 1+(-120/49) * d ^ 2) ((-800/49)+(400/49) * d ^ 1+(400/49) * d ^ 2) ((480/49) * d ^ 1+(800/49) * d ^ 2) ((-1600/49) * d ^ 1+(-8000/147) * d ^ 2) ((-960/49) * d ^ 2) ((3200/49) * d ^ 2) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dbf, drr, late ht.1, dph, ph, left_half ht.2, poly10]
  ring

theorem fr_2 (d : ℝ) : ∫ t in (1 / 2 : ℝ)..(1), dff d t * drr t = ∫ t in (1 / 2 : ℝ)..(1), poly10
    ((240/49)+(-360/49) * d ^ 1+(-760/49) * d ^ 2) ((-1040/49)+(360/7) * d ^ 1+(2920/21) * d ^ 2) ((800/49)+(-5840/49) * d ^ 1+(-70160/147) * d ^ 2) ((5280/49) * d ^ 1+(39840/49) * d ^ 2) ((-1600/49) * d ^ 1+(-108800/147) * d ^ 2) ((16960/49) * d ^ 2) ((-3200/49) * d ^ 2) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dff, dbf, drr, late (le_trans (by norm_num) ht.1), dph, ph, right_half ht.1, poly10]
  ring

theorem pp_1 : ∫ t in (0 : ℝ)..(1 / 2), dps t ^ 2 = ∫ t in (0 : ℝ)..(1 / 2), poly10
    (0) (0) ((64)) (0) ((-256)) (0) ((256)) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dps, dph, ph, left_half ht.2, poly10]
  ring

theorem pp_2 : ∫ t in (1 / 2 : ℝ)..(1), dps t ^ 2 = ∫ t in (1 / 2 : ℝ)..(1), poly10
    ((256)) ((-1536)) ((3840)) ((-5120)) ((3840)) ((-1536)) ((256)) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dps, dph, ph, right_half ht.1, poly10]
  ring

theorem rr_1 : ∫ t in (3 / 10 : ℝ)..(1), drr t ^ 2 = ∫ t in (3 / 10 : ℝ)..(1), poly10
    ((3600/2401)) ((-24000/2401)) ((40000/2401)) (0) (0) (0) (0) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [drr, late ht.1, poly10]
  ring

theorem kk_1 : ∫ t in (3 / 10 : ℝ)..(1), dkk t ^ 2 = ∫ t in (3 / 10 : ℝ)..(1), poly10
    ((1849/441)) ((86/63)) ((-12722/441)) ((1027/147)) ((30523/588)) ((-1980/49)) ((400/49)) (0) (0) (0) (0) t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [dkk, indicator_of_mem (mem_Ici.2 ht.1), kpoly, aa, poly10]
  ring

theorem split {F : ℝ → ℝ} (hF : ∀ s t, IntervalIntegrable F volume s t) (m : ℝ) :
    ∫ t in (0 : ℝ)..1, F t = (∫ t in (0 : ℝ)..m, F t) + ∫ t in m..1, F t :=
  (intervalIntegral.integral_add_adjacent_intervals (hF _ _) (hF _ _)).symm

theorem int_ff (d : ℝ) : ∫ t in (0 : ℝ)..1, dff d t ^ 2
    = 4 / 3 + 46 / 315 * d ^ 2 + 32 / 315 * d ^ 3 + 1649 / 41580 * d ^ 4 := by
  rw [split (F := fun t => dff d t ^ 2)
    (fun s t => ((continuous_dff d).pow 2).intervalIntegrable s t) (1 / 2), ff_1, ff_2,
    int_poly10, int_poly10]
  simp only [poly10]
  ring

theorem int_fg (d : ℝ) : ∫ t in (0 : ℝ)..1, dff d t * dgg d t
    = -(4 / 3) + 2 / 315 * d ^ 2 + 32 / 315 * d ^ 3 + 389 / 13860 * d ^ 4 := by
  rw [split (F := fun t => dff d t * dgg d t)
    (fun s t => ((continuous_dff d).mul (continuous_dgg d)).intervalIntegrable s t) (1 / 2),
    fg_1, fg_2, int_poly10, int_poly10]
  simp only [poly10]
  ring

theorem int_pp : ∫ t in (0 : ℝ)..1, dps t ^ 2 = 172 / 105 := by
  rw [split (F := fun t => dps t ^ 2) (fun s t => (continuous_dps.pow 2).intervalIntegrable s t) (1 / 2), pp_1, pp_2,
    int_poly10, int_poly10]
  simp only [poly10]
  norm_num

theorem int_rr : ∫ t in (0 : ℝ)..1, drr t ^ 2 = 40 / 21 := by
  have z : ∫ t in (0 : ℝ)..(3 / 10), drr t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    simp [drr, early ht.2]
  rw [split (F := fun t => drr t ^ 2) (fun s t => (continuous_drr.pow 2).intervalIntegrable s t) (3 / 10), z, rr_1, int_poly10]
  simp only [poly10]
  norm_num

theorem int_fr (d : ℝ) : ∫ t in (0 : ℝ)..1, dff d t * drr t
    = -(218 / 245 + 37729 / 183750 * d + 1237382 / 9646875 * d ^ 2) := by
  have hF : ∀ s t, IntervalIntegrable (fun t => dff d t * drr t) volume s t := fun s t =>
    ((continuous_dff d).mul continuous_drr).intervalIntegrable s t
  have z : ∫ t in (0 : ℝ)..(3 / 10), dff d t * drr t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    simp [drr, early ht.2]
  rw [split hF (3 / 10), z, ← intervalIntegral.integral_add_adjacent_intervals (hF _ (1 / 2)) (hF _ _),
    fr_1, fr_2, int_poly10, int_poly10]
  simp only [poly10]
  ring

theorem int_kk : ∫ t in (0 : ℝ)..1, dkk t ^ 2 = 39148781 / 54000000 := by
  have z : ∫ t in (0 : ℝ)..(3 / 10), dkk t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
    have h : ∀ᵐ t : ℝ, t ≠ 3 / 10 := by simp [ae_iff, measure_singleton]
    filter_upwards [h] with t h1 h2
    rw [uIoc_of_le (by norm_num)] at h2
    have : t ∉ Ici (3 / 10 : ℝ) := not_le.2 (lt_of_le_of_ne h2.2 h1)
    simp [dkk, indicator_of_notMem this]
  rw [split clock_kk.sq (3 / 10), z, kk_1, int_poly10]
  simp only [poly10]
  norm_num

/-! ### Inequalities at each moment -/

theorem ph_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ ph t ∧ ph t ≤ 1 := by
  rcases le_total t (1 / 2) with h | h
  · rw [ph, left_half h]
    constructor <;> nlinarith
  · rw [ph, right_half h]
    constructor <;> nlinarith

theorem ph_flip (t : ℝ) : ph (1 - t) = 1 - ph t := by
  rcases le_total t (1 / 2) with h | h
  · rw [ph, ph, left_half h, right_half (by linarith)]
    ring
  · rw [ph, ph, right_half h, left_half (by linarith)]
    ring

theorem dph_flip (t : ℝ) : dph (1 - t) = dph t := by
  rcases le_total t (1 / 2) with h | h
  · rw [dph, dph, left_half h, right_half (by linarith)]
    ring
  · rw [dph, dph, right_half h, left_half (by linarith)]
    ring

theorem gg_eq (d t : ℝ) : gg d t = ff d (1 - t) := by rw [gg, ff, ph_flip]
theorem dgg_eq (d t : ℝ) : dgg d t = -dff d (1 - t) := by rw [dgg, dff, ph_flip, dph_flip]

theorem flip_int (F : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, F (1 - t) = ∫ t in (0 : ℝ)..1, F t := by
  rw [intervalIntegral.integral_comp_sub_left]
  norm_num

theorem int_gg (d : ℝ) : ∫ t in (0 : ℝ)..1, dgg d t ^ 2
    = 4 / 3 + 46 / 315 * d ^ 2 + 32 / 315 * d ^ 3 + 1649 / 41580 * d ^ 4 := by
  rw [← int_ff]
  simp only [dgg_eq, neg_sq]
  exact flip_int fun t => dff d t ^ 2

theorem int_gr (d : ℝ) : ∫ t in (0 : ℝ)..1, dgg d t * -drr (1 - t)
    = -(218 / 245 + 37729 / 183750 * d + 1237382 / 9646875 * d ^ 2) := by
  rw [← int_fr]
  simp only [dgg_eq, neg_mul_neg]
  exact flip_int fun t => dff d t * drr t

theorem bf_low {d x : ℝ} (d0 : 0 ≤ d) (_d1 : d ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    1 - x ≤ bf d x := by
  have h : 0 ≤ d * x * (1 / 2 + d / 2 - d * x / 3) := by
    refine mul_nonneg (mul_nonneg d0 x0) ?_
    nlinarith [mul_le_mul_of_nonneg_left x1 d0]
  rw [bf]
  nlinarith [mul_nonneg (sub_nonneg.2 x1) h]

theorem bf_balance {d x : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    1 ≤ bf d x ^ 2 + bf d (1 - x) ^ 2 + 2 * (1 - d) * (bf d x * bf d (1 - x)) := by
  set m := x * (1 - x) with hm
  have m0 : 0 ≤ m := mul_nonneg x0 (by linarith)
  have m1 : m ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have e : bf d x ^ 2 + bf d (1 - x) ^ 2 + 2 * (1 - d) * (bf d x * bf d (1 - x)) - 1
      = 2 * d ^ 2 * m * ((1 - d) / 6 + m * (1 / 2 - d / 4 - d ^ 2 / 9 - (1 / 12 + m / 9) * d ^ 3)) := by
    rw [hm, bf, bf]
    ring
  have b : 0 ≤ 1 / 2 - d / 4 - d ^ 2 / 9 - (1 / 12 + m / 9) * d ^ 3 := by
    have a2 : d ^ 2 ≤ 1 := by nlinarith
    have a3 : d ^ 3 ≤ 1 := by nlinarith [mul_nonneg d0 (sub_nonneg.2 a2)]
    have a4 : 0 ≤ d ^ 3 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 m1) a4]
  have : 0 ≤ 2 * d ^ 2 * m * ((1 - d) / 6
      + m * (1 / 2 - d / 4 - d ^ 2 / 9 - (1 / 12 + m / 9) * d ^ 3)) :=
    mul_nonneg (by positivity) (add_nonneg (by linarith) (mul_nonneg m0 b))
  linarith

/-- Increasing in `d`, so only `d = 1` matters. -/
theorem bf_top {d x : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    bf d x ≤ (1 - x) * (1 + x - x ^ 2 / 3) := by
  rw [bf]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1 : d * (1 / 2 + d / 2 - d * x / 3) ≤ 1 - x / 3 := by
    nlinarith [mul_nonneg d0 (sub_nonneg.2 d1), mul_nonneg (mul_nonneg d0 d0) x0,
      mul_nonneg x0 (sub_nonneg.2 (show d ^ 2 ≤ 1 by nlinarith)),
      mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 (show d ^ 2 ≤ 1 by nlinarith))]
  nlinarith [mul_le_mul_of_nonneg_left h1 x0]

theorem ff_le_aa {d t : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h0 : 3 / 10 ≤ t) (h1 : t ≤ 1) :
    ff d t ≤ aa t ^ 2 := by
  have hp := ph_mem (by linarith : 0 ≤ t) h1
  refine (bf_top d0 d1 hp.1 hp.2).trans ?_
  rcases le_total t (1 / 2) with h | h
  · rw [ph, left_half h, aa]
    have x0 : 0 ≤ t - 3 / 10 := by linarith
    have y0 : 0 ≤ 1 / 2 - t := by linarith
    have e : (11 / 6 * (1 - t) - (1 - t) ^ 3 / 2) ^ 2 - (1 - (2 * t ^ 2 - 4 * 0 ^ 2)) *
        (1 + (2 * t ^ 2 - 4 * 0 ^ 2) - (2 * t ^ 2 - 4 * 0 ^ 2) ^ 2 / 3) = 5 ^ 6 *
        (9987457/36000000 * 1 * (t - 3 / 10) ^ 0 * (1 / 2 - t) ^ 6 + 184829/864000 * 6 * (t - 3 / 10) ^ 1 * (1 / 2 - t) ^ 5 + 3331199/21600000 * 15 * (t - 3 / 10) ^ 2 * (1 / 2 - t) ^ 4 + 146419/1440000 * 20 * (t - 3 / 10) ^ 3 * (1 / 2 - t) ^ 3 + 10339/172800 * 15 * (t - 3 / 10) ^ 4 * (1 / 2 - t) ^ 2 + 1109/34560 * 6 * (t - 3 / 10) ^ 5 * (1 / 2 - t) ^ 1 + 49/2304 * 1 * (t - 3 / 10) ^ 6 * (1 / 2 - t) ^ 0) := by
      ring
    have : 0 ≤ (5 : ℝ) ^ 6 * (9987457/36000000 * 1 * (t - 3 / 10) ^ 0 * (1 / 2 - t) ^ 6 + 184829/864000 * 6 * (t - 3 / 10) ^ 1 * (1 / 2 - t) ^ 5 + 3331199/21600000 * 15 * (t - 3 / 10) ^ 2 * (1 / 2 - t) ^ 4 + 146419/1440000 * 20 * (t - 3 / 10) ^ 3 * (1 / 2 - t) ^ 3 + 10339/172800 * 15 * (t - 3 / 10) ^ 4 * (1 / 2 - t) ^ 2 + 1109/34560 * 6 * (t - 3 / 10) ^ 5 * (1 / 2 - t) ^ 1 + 49/2304 * 1 * (t - 3 / 10) ^ 6 * (1 / 2 - t) ^ 0) := by
      positivity
    linarith
  · rw [ph, right_half h, aa]
    have e : (11 / 6 * (1 - t) - (1 - t) ^ 3 / 2) ^ 2 - (1 - (2 * t ^ 2 - 4 * (t - 1 / 2) ^ 2)) *
        (1 + (2 * t ^ 2 - 4 * (t - 1 / 2) ^ 2) - (2 * t ^ 2 - 4 * (t - 1 / 2) ^ 2) ^ 2 / 3)
        = (1 - t) ^ 2 * (35 / 12 * ((1 - t) ^ 2 - 3 / 35) ^ 2 + 2 / 315) := by
      ring
    have : 0 ≤ (1 - t) ^ 2 * (35 / 12 * ((1 - t) ^ 2 - 3 / 35) ^ 2 + 2 / 315) := by positivity
    linarith

theorem lift_enough {d t : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h1 : t ≤ 1) :
    ff d t * rr t ≤ kk t ^ 2 := by
  rcases le_total t (3 / 10) with h | h
  · simp [rr, kk, early h]
  · rw [rr, kk, mul_pow]
    exact mul_le_mul_of_nonneg_right (ff_le_aa d0 d1 h h1) (sq_nonneg _)

/-! ### Values at the two ends -/

theorem ph_zero : ph 0 = 0 := by rw [ph, left_half (by norm_num)]; norm_num
theorem ph_one : ph 1 = 1 := by rw [ph, right_half (by norm_num)]; norm_num
theorem ff_zero (d : ℝ) : ff d 0 = 1 := by rw [ff, ph_zero, bf]; ring
theorem ff_one (d : ℝ) : ff d 1 = 0 := by rw [ff, ph_one, bf]; ring
theorem gg_zero (d : ℝ) : gg d 0 = 0 := by rw [gg, ph_zero, bf]; ring
theorem gg_one (d : ℝ) : gg d 1 = 1 := by rw [gg, ph_one, bf]; ring
theorem rr_zero : rr 0 = 0 := by rw [rr, early (by norm_num)]; norm_num
theorem rr_one : rr 1 = 1 := by rw [rr, late (by norm_num)]; norm_num
theorem ps_zero : ps 0 = 0 := by rw [ps, ph_zero]; norm_num
theorem ps_one : ps 1 = 1 := by rw [ps, ph_one]; norm_num
theorem kk_zero : kk 0 = 0 := by rw [kk, early (by norm_num), mul_zero]
theorem kk_one : kk 1 = 0 := by rw [kk, aa]; norm_num

end Roundness
