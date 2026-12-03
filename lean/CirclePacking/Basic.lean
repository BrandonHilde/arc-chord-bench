import Mathlib

/-!
# Packing unit circles in a circle: checking a packing by whole-number arithmetic

`Packable r k` says that `k` unit circles fit, without overlapping, inside a circle of radius `r`.
It is the definition used by the Left to Solve statement of OEIS A023393.

Two ways of proving `Packable` are provided.

* `packable_of_int`: the centres are fractions with a common denominator. The conditions become
  comparisons between whole numbers, which Lean's kernel evaluates.

* `packable_of_cert`: the centres are algebraic numbers, given by polynomials evaluated at a root `x`
  of a whole-number polynomial, and the outer radius is exactly `1 + √x`. Each condition is one of two
  kinds. Circles that touch need an exact identity "this polynomial is zero at `x`", proved by showing
  the polynomial is a multiple of the minimal polynomial (`vanishes`). Circles that do not touch need
  a strict inequality, proved from fractions that bracket each quantity (`ivq`, `sepFar`, `wallFar`).

No axioms beyond Lean's standard three are used (`decide +kernel` runs in the kernel; `native_decide`
is not used).
-/

namespace CirclePacking

/-- `k` unit circles can be packed in a circle of radius `r`: the centres are at distance at most
`r - 1` from the origin and at distance at least `2` from each other. -/
def Packable (r : ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ + 1 ≤ r) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

theorem Packable.mono {r s : ℝ} {k : ℕ} (h : Packable r k) (hrs : r ≤ s) : Packable s k := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun i => (h1 i).trans hrs, h2⟩

/-- Centres given by coordinates. -/
theorem packable_of_coords {k : ℕ} (X Y : Fin k → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hwall : ∀ i, X i ^ 2 + Y i ^ 2 ≤ b ^ 2)
    (hsep : ∀ i j, i ≠ j → 4 ≤ (X i - X j) ^ 2 + (Y i - Y j) ^ 2) :
    Packable (b + 1) k := by
  refine ⟨fun i => !₂[X i, Y i], ?_, ?_⟩
  · intro i
    have h : ‖(!₂[X i, Y i] : EuclideanSpace ℝ (Fin 2))‖ ≤ b := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      calc √(X i ^ 2 + Y i ^ 2) ≤ √(b ^ 2) := Real.sqrt_le_sqrt (by simpa using hwall i)
        _ = b := Real.sqrt_sq hb
    linarith
  · intro i j hij
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    apply Real.le_sqrt_of_sq_le
    have := hsep i j hij
    norm_num
    simpa using this

/-! Two small tools for assembling a statement about every item of an explicit list. -/

theorem forall_nil {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := by simp

theorem forall_cons {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a)
    (hl : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

/-! ## Centres with fractional coordinates -/

/-- Centres `(p / m, q / m)` listed as whole-number pairs `(p, q)`; outer radius `r / m + 1`. -/
theorem packable_of_int (pts : List (ℤ × ℤ)) (m r : ℤ) (hm : 0 < m) (hr : 0 ≤ r)
    (hwall : ∀ p ∈ pts, p.1 * p.1 + p.2 * p.2 ≤ r * r)
    (hsep : pts.Pairwise fun p q =>
      4 * (m * m) ≤ (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) :
    Packable ((r : ℝ) / m + 1) pts.length := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply packable_of_coords (fun i => ((pts[i].1 : ℤ) : ℝ) / m) (fun i => ((pts[i].2 : ℤ) : ℝ) / m)
  · exact div_nonneg (by exact_mod_cast hr) hm'.le
  · intro i
    have h := hwall pts[i] (List.getElem_mem _)
    have h' : ((pts[i].1 : ℤ) : ℝ) * pts[i].1 + (pts[i].2 : ℝ) * pts[i].2 ≤ (r : ℝ) * r := by
      exact_mod_cast h
    rw [div_pow, div_pow, div_pow, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · have key : ∀ i j : Fin pts.length, i < j →
        (4 : ℝ) ≤ ((pts[i].1 : ℝ) / m - (pts[j].1 : ℝ) / m) ^ 2
          + ((pts[i].2 : ℝ) / m - (pts[j].2 : ℝ) / m) ^ 2 := by
      intro i j hij
      have h := (List.pairwise_iff_getElem.mp hsep) i j i.2 j.2 hij
      have h' : (4 : ℝ) * (m * m) ≤ ((pts[i].1 : ℝ) - pts[j].1) * ((pts[i].1 : ℝ) - pts[j].1)
          + ((pts[i].2 : ℝ) - pts[j].2) * ((pts[i].2 : ℝ) - pts[j].2) := by
        exact_mod_cast h
      rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity)]
      nlinarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · have := key j i h
      nlinarith

/-! ## Polynomials as lists of whole numbers -/

/-- Value at `x`, in any commutative ring, of the polynomial whose coefficients are listed constant
term first. -/
def ev {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | c :: l, x => (c : R) + x * ev l x

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psmul c p

def psub (p q : List ℤ) : List ℤ := padd p (psmul (-1) q)

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

section
variable {R : Type*} [CommRing R]

theorem ev_padd (p q : List ℤ) (x : R) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q => simp [padd, ev, ih]; ring

theorem ev_psmul (c : ℤ) (p : List ℤ) (x : R) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih => simp [psmul, ev, ih]; ring

theorem ev_psub (p q : List ℤ) (x : R) : ev (psub p q) x = ev p x - ev q x := by
  simp [psub, ev_padd, ev_psmul]; ring

theorem ev_pmul (p q : List ℤ) (x : R) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih => simp [pmul, ev, ev_padd, ev_psmul, ih]; ring

theorem ev_of_all_zero (l : List ℤ) (h : ∀ c ∈ l, c = 0) (x : R) : ev l x = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c = 0 := h c (by simp)
    have hl : ev l x = 0 := ih (fun d hd => h d (by simp [hd]))
    simp [ev, hc, hl]

end

theorem continuous_ev (l : List ℤ) : Continuous (fun x : ℝ => ev l x) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

/-- The same value for a whole-number argument, written with the basic operations only so that the
kernel evaluates it quickly. -/
def evZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: l, b => c + b * evZ l b

theorem evZ_eq (l : List ℤ) (b : ℤ) : evZ l b = ev l b := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [evZ, ev, ih]

/-! ## Size of a polynomial: the sum of the absolute values of its coefficients -/

def l1 : List ℤ → ℤ
  | [] => 0
  | c :: l => (c.natAbs : ℤ) + l1 l

theorem l1_nonneg (l : List ℤ) : 0 ≤ l1 l := by
  induction l with
  | nil => simp [l1]
  | cons c l ih => simp only [l1]; positivity

theorem l1_padd_le (p q : List ℤ) : l1 (padd p q) ≤ l1 p + l1 q := by
  induction p generalizing q with
  | nil => simp [padd, l1]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, l1]
    | cons b q =>
      have h := ih q
      have h' : |a + b| ≤ |a| + |b| := abs_add_le a b
      simp only [padd, l1, Int.natCast_natAbs]
      linarith

theorem l1_psmul (c : ℤ) (p : List ℤ) : l1 (psmul c p) = |c| * l1 p := by
  induction p with
  | nil => simp [psmul, l1]
  | cons a p ih => simp only [psmul, l1, Int.natCast_natAbs, ih, abs_mul]; ring

theorem l1_psub_le (p q : List ℤ) : l1 (psub p q) ≤ l1 p + l1 q := by
  have h := l1_padd_le p (psmul (-1) q)
  rw [l1_psmul] at h
  simpa [psub] using h

theorem l1_pmul_le (p q : List ℤ) : l1 (pmul p q) ≤ l1 p * l1 q := by
  induction p with
  | nil => simp [pmul, l1]
  | cons a p ih =>
    have h := l1_padd_le (psmul a q) (0 :: pmul p q)
    rw [l1_psmul] at h
    simp only [pmul, l1, Int.natCast_natAbs, Int.natAbs_zero, Int.natCast_zero, zero_add] at h ⊢
    nlinarith

/-- A polynomial whose size is below `b` and whose value at `b` is zero has all coefficients zero. -/
theorem zero_of_small (b : ℤ) (l : List ℤ) (hl : l1 l < b) (h : ev l b = 0) : ∀ c ∈ l, c = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [ev, Int.cast_id] at h
    simp only [l1, Int.natCast_natAbs] at hl
    have hnn := l1_nonneg l
    have hc : c = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := b) ⟨-ev l b, by linarith⟩ (by linarith)
    have hb : 0 < b := by have := abs_nonneg c; linarith
    have hev : ev l b = 0 := by
      rw [hc] at h
      rcases mul_eq_zero.mp (by linarith : b * ev l b = 0) with h' | h'
      · exact absurd h' hb.ne'
      · exact h'
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact ih (by linarith [abs_nonneg c]) hev d hd

/-! ## Expressions built from polynomials

An expression can be evaluated at a real number, or at a large whole number `b`. The second is
quick, and by `zero_of_small` it decides whether the expression is the zero polynomial. -/

inductive PExpr
  | lit (l : List ℤ)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)

namespace PExpr

def toList : PExpr → List ℤ
  | lit l => l
  | add a b => padd a.toList b.toList
  | sub a b => psub a.toList b.toList
  | mul a b => pmul a.toList b.toList

def eval {R : Type*} [CommRing R] (x : R) : PExpr → R
  | lit l => ev l x
  | add a b => a.eval x + b.eval x
  | sub a b => a.eval x - b.eval x
  | mul a b => a.eval x * b.eval x

def evalZ (x : ℤ) : PExpr → ℤ
  | lit l => evZ l x
  | add a b => a.evalZ x + b.evalZ x
  | sub a b => a.evalZ x - b.evalZ x
  | mul a b => a.evalZ x * b.evalZ x

/-- An upper bound for the size of the expanded polynomial. -/
def norm : PExpr → ℤ
  | lit l => l1 l
  | add a b => a.norm + b.norm
  | sub a b => a.norm + b.norm
  | mul a b => a.norm * b.norm

theorem ev_toList {R : Type*} [CommRing R] (e : PExpr) (x : R) : ev e.toList x = e.eval x := by
  induction e with
  | lit l => rfl
  | add a b iha ihb => simp [toList, eval, ev_padd, iha, ihb]
  | sub a b iha ihb => simp [toList, eval, ev_psub, iha, ihb]
  | mul a b iha ihb => simp [toList, eval, ev_pmul, iha, ihb]

theorem evalZ_eq (e : PExpr) (x : ℤ) : e.evalZ x = e.eval x := by
  induction e with
  | lit l => exact evZ_eq l x
  | add a b iha ihb => simp [evalZ, eval, iha, ihb]
  | sub a b iha ihb => simp [evalZ, eval, iha, ihb]
  | mul a b iha ihb => simp [evalZ, eval, iha, ihb]

theorem l1_toList_le (e : PExpr) : l1 e.toList ≤ e.norm := by
  induction e with
  | lit l => exact le_refl _
  | add a b iha ihb => exact (l1_padd_le _ _).trans (add_le_add iha ihb)
  | sub a b iha ihb => exact (l1_psub_le _ _).trans (add_le_add iha ihb)
  | mul a b iha ihb =>
    exact (l1_pmul_le _ _).trans
      (mul_le_mul iha ihb (l1_nonneg _) ((l1_nonneg _).trans iha))

end PExpr

/-- The digits of `z` in base `b`, each between `-b/2` and `b/2`, lowest first. -/
def unpack (b : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k + 1, z => ((z + b / 2) % b - b / 2) :: unpack b k ((z - ((z + b / 2) % b - b / 2)) / b)

/-- The check that the expression `e` is a multiple of the polynomial `P`. The values at `b` are
divided, the quotient is read as a polynomial `q` (its digits in base `b`), and then `e = q * P` is
confirmed at `b` together with the size condition that makes this an identity of polynomials. -/
def vanishes (b : ℤ) (fuel : ℕ) (P : List ℤ) (e : PExpr) : Bool :=
  decide (e.evalZ b = evZ (unpack b fuel (e.evalZ b / evZ P b)) b * evZ P b) &&
    decide (e.norm + l1 (unpack b fuel (e.evalZ b / evZ P b)) * l1 P < b)

theorem vanishes_spec (b : ℤ) (fuel : ℕ) (P : List ℤ) (e : PExpr) (x : ℝ) (hroot : ev P x = 0)
    (h : vanishes b fuel P e = true) : e.eval x = 0 := by
  simp only [vanishes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize unpack b fuel (e.evalZ b / evZ P b) = q at h1 h2
  have hz : ev (PExpr.sub e (PExpr.mul (PExpr.lit q) (PExpr.lit P))).toList b = 0 := by
    rw [PExpr.ev_toList]
    simp only [PExpr.eval, ← PExpr.evalZ_eq, ← evZ_eq]
    linarith
  have hn : l1 (PExpr.sub e (PExpr.mul (PExpr.lit q) (PExpr.lit P))).toList < b :=
    lt_of_le_of_lt (PExpr.l1_toList_le _) (by simpa [PExpr.norm] using h2)
  have hall := zero_of_small b _ hn hz
  have hx := ev_of_all_zero _ hall x
  rw [PExpr.ev_toList] at hx
  simp only [PExpr.eval, hroot, mul_zero, sub_zero] at hx
  exact hx

/-! ## Bracketing a polynomial's value between two fractions -/

/-- For `lo ≤ x ≤ hi` with `0 ≤ lo`, the value of `l` at `x` lies between the two returned numbers. -/
def ivq (lo hi : ℚ) : List ℤ → ℚ × ℚ
  | [] => (0, 0)
  | c :: l => ((c : ℚ) + min (lo * (ivq lo hi l).1) (hi * (ivq lo hi l).1),
      (c : ℚ) + max (lo * (ivq lo hi l).2) (hi * (ivq lo hi l).2))

theorem ivq_spec (lo hi : ℚ) (x : ℝ) (h0 : 0 ≤ lo) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ))
    (l : List ℤ) : ((ivq lo hi l).1 : ℝ) ≤ ev l x ∧ ev l x ≤ ((ivq lo hi l).2 : ℝ) := by
  induction l with
  | nil => simp [ivq, ev]
  | cons c l ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
    have hx : 0 ≤ x := h0'.trans h1
    simp only [ivq, ev]
    push_cast
    constructor
    · have : min ((lo : ℝ) * (ivq lo hi l).1) (hi * (ivq lo hi l).1) ≤ x * ev l x := by
        rcases le_total 0 ((ivq lo hi l).1 : ℝ) with h | h
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
      linarith
    · have : x * ev l x ≤ max ((lo : ℝ) * (ivq lo hi l).2) (hi * (ivq lo hi l).2) := by
        rcases le_total 0 ((ivq lo hi l).2 : ℝ) with h | h
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · exact le_trans (by nlinarith) (le_max_left _ _)
      linarith

/-- The real number `v` lies between the two fractions. -/
def Within (v : ℝ) (b : ℚ × ℚ) : Prop := (b.1 : ℝ) ≤ v ∧ v ≤ (b.2 : ℝ)

theorem within_of_ivq (lo hi : ℚ) (x : ℝ) (h0 : 0 ≤ lo) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ))
    (l : List ℤ) (b : ℚ × ℚ) (hb : b.1 ≤ (ivq lo hi l).1 ∧ (ivq lo hi l).2 ≤ b.2) :
    Within (ev l x) b := by
  obtain ⟨hA, hB⟩ := ivq_spec lo hi x h0 h1 h2 l
  have hb1 : (b.1 : ℝ) ≤ (ivq lo hi l).1 := by exact_mod_cast hb.1
  have hb2 : ((ivq lo hi l).2 : ℝ) ≤ b.2 := by exact_mod_cast hb.2
  exact ⟨hb1.trans hA, hB.trans hb2⟩

theorem pos_of_within {v : ℝ} {b : ℚ × ℚ} (h : Within v b) (hb : 0 < b.1) : 0 < v := by
  have : (0 : ℝ) < b.1 := by exact_mod_cast hb
  exact this.trans_le h.1

/-- Bracket for a difference. -/
def diff (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 - q.2, p.2 - q.1)

theorem within_diff {u v : ℝ} {p q : ℚ × ℚ} (hu : Within u p) (hv : Within v q) :
    Within (u - v) (diff p q) := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  constructor <;> simp only [diff] <;> push_cast <;> linarith

/-- A lower bound for a square. -/
def sqLow (b : ℚ × ℚ) : ℚ := if 0 < b.1 then b.1 * b.1 else if b.2 < 0 then b.2 * b.2 else 0

/-- An upper bound for a square. -/
def sqHigh (b : ℚ × ℚ) : ℚ := max (b.1 * b.1) (b.2 * b.2)

theorem sqLow_nonneg (b : ℚ × ℚ) : 0 ≤ sqLow b := by
  unfold sqLow
  split_ifs <;> first | exact mul_self_nonneg _ | exact le_refl _

theorem sqLow_le {v : ℝ} {b : ℚ × ℚ} (h : Within v b) : (sqLow b : ℝ) ≤ v ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  unfold sqLow
  split_ifs with ha hb
  · have : (0 : ℝ) < b.1 := by exact_mod_cast ha
    push_cast; nlinarith
  · have : (b.2 : ℝ) < 0 := by exact_mod_cast hb
    push_cast; nlinarith
  · push_cast; positivity

theorem le_sqHigh {v : ℝ} {b : ℚ × ℚ} (h : Within v b) : v ^ 2 ≤ (sqHigh b : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  unfold sqHigh
  push_cast
  rcases le_total 0 v with hv | hv
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

/-! ## The two packing conditions

Centre number `i` is the point `(a_i / √E, t_i / √(E * F))`, where `a_i`, `t_i`, `E`, `F` are the
values at `x` of whole-number polynomials. -/

/-- Centre `p` is inside the outer circle. -/
def WallAt (x : ℝ) (E F : List ℤ) (p : List ℤ × List ℤ) : Prop :=
  ev p.1 x ^ 2 * ev F x + ev p.2 x ^ 2 ≤ x * ev E x * ev F x

/-- Centres `p` and `q` are at least 2 apart. -/
def SepAt (x : ℝ) (E F : List ℤ) (p q : List ℤ × List ℤ) : Prop :=
  4 * ev E x * ev F x ≤ (ev p.1 x - ev q.1 x) ^ 2 * ev F x + (ev p.2 x - ev q.2 x) ^ 2

/-- Check for a circle that does not touch the outer circle. -/
def wallFar (lo : ℚ) (a t E F : ℚ × ℚ) : Bool :=
  decide (0 < lo) && decide (0 < E.1) && decide (0 < F.1) &&
    decide (sqHigh a * F.2 + sqHigh t ≤ lo * E.1 * F.1)

theorem wallFar_spec {x : ℝ} {E F : List ℤ} {p : List ℤ × List ℤ} {lo : ℚ} {ba bt bE bF : ℚ × ℚ}
    (hx : (lo : ℝ) ≤ x) (ha : Within (ev p.1 x) ba) (ht : Within (ev p.2 x) bt)
    (hE : Within (ev E x) bE) (hF : Within (ev F x) bF) (h : wallFar lo ba bt bE bF = true) :
    WallAt x E F p := by
  simp only [wallFar, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlo, hE0⟩, hF0⟩, hmain⟩ := h
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hE0' : (0 : ℝ) < bE.1 := by exact_mod_cast hE0
  have hF0' : (0 : ℝ) < bF.1 := by exact_mod_cast hF0
  have hmain' : (sqHigh ba : ℝ) * bF.2 + sqHigh bt ≤ lo * bE.1 * bF.1 := by exact_mod_cast hmain
  have s1 := le_sqHigh ha
  have s2 := le_sqHigh ht
  have s0 : 0 ≤ ev p.1 x ^ 2 := sq_nonneg _
  have hF1 : (0 : ℝ) < ev F x := hF0'.trans_le hF.1
  have step1 : ev p.1 x ^ 2 * ev F x ≤ (sqHigh ba : ℝ) * bF.2 :=
    mul_le_mul s1 hF.2 hF1.le (s0.trans s1)
  have step2 : (lo : ℝ) * bE.1 * bF.1 ≤ x * ev E x * ev F x :=
    mul_le_mul (mul_le_mul hx hE.1 hE0'.le (hlo'.le.trans hx)) hF.1 hF0'.le
      (mul_nonneg (hlo'.le.trans hx) (hE0'.le.trans hE.1))
  unfold WallAt
  linarith

/-- Check for two circles that do not touch. -/
def sepFar (ai aj ti tj E F : ℚ × ℚ) : Bool :=
  decide (0 < E.1) && decide (0 < F.1) &&
    decide (4 * E.2 * F.2 ≤ sqLow (diff ai aj) * F.1 + sqLow (diff ti tj))

theorem sepFar_spec {x : ℝ} {E F : List ℤ} {p q : List ℤ × List ℤ} {bai baj bti btj bE bF : ℚ × ℚ}
    (hai : Within (ev p.1 x) bai) (haj : Within (ev q.1 x) baj) (hti : Within (ev p.2 x) bti)
    (htj : Within (ev q.2 x) btj) (hE : Within (ev E x) bE) (hF : Within (ev F x) bF)
    (h : sepFar bai baj bti btj bE bF = true) : SepAt x E F p q := by
  simp only [sepFar, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hE0, hF0⟩, hmain⟩ := h
  have hE0' : (0 : ℝ) < bE.1 := by exact_mod_cast hE0
  have hF0' : (0 : ℝ) < bF.1 := by exact_mod_cast hF0
  have hmain' : (4 : ℝ) * bE.2 * bF.2 ≤ sqLow (diff bai baj) * bF.1 + sqLow (diff bti btj) := by
    exact_mod_cast hmain
  have s1 := sqLow_le (within_diff hai haj)
  have s2 := sqLow_le (within_diff hti htj)
  have n1 : (0 : ℝ) ≤ sqLow (diff bai baj) := by exact_mod_cast sqLow_nonneg _
  have hE1 : (0 : ℝ) < ev E x := hE0'.trans_le hE.1
  have hF1 : (0 : ℝ) < ev F x := hF0'.trans_le hF.1
  have step1 : (sqLow (diff bai baj) : ℝ) * bF.1 ≤ (ev p.1 x - ev q.1 x) ^ 2 * ev F x :=
    mul_le_mul s1 hF.1 hF0'.le (n1.trans s1)
  have step2 : 4 * ev E x * ev F x ≤ (4 : ℝ) * bE.2 * bF.2 :=
    mul_le_mul (by linarith [hE.2]) hF.2 hF1.le (by linarith [hE.2, hE1])
  unfold SepAt
  linarith

/-- The expression that is zero when centre `p` is exactly on the wall. -/
def wallExpr (E F : List ℤ) (p : List ℤ × List ℤ) : PExpr :=
  .sub (.mul (.lit [0, 1]) (.mul (.lit E) (.lit F)))
    (.add (.mul (.mul (.lit p.1) (.lit p.1)) (.lit F)) (.mul (.lit p.2) (.lit p.2)))

/-- The expression that is zero when centres `p` and `q` are exactly 2 apart. -/
def sepExpr (E F : List ℤ) (p q : List ℤ × List ℤ) : PExpr :=
  .sub (.add (.mul (.mul (.sub (.lit p.1) (.lit q.1)) (.sub (.lit p.1) (.lit q.1))) (.lit F))
      (.mul (.sub (.lit p.2) (.lit q.2)) (.sub (.lit p.2) (.lit q.2))))
    (.mul (.lit [4]) (.mul (.lit E) (.lit F)))

theorem wallTouch_spec {x : ℝ} {P E F : List ℤ} {p : List ℤ × List ℤ} (b : ℤ) (fuel : ℕ)
    (hroot : ev P x = 0) (h : vanishes b fuel P (wallExpr E F p) = true) : WallAt x E F p := by
  have hz := vanishes_spec b fuel P _ x hroot h
  simp only [wallExpr, PExpr.eval, ev] at hz
  push_cast at hz
  unfold WallAt
  linarith

theorem sepTouch_spec {x : ℝ} {P E F : List ℤ} {p q : List ℤ × List ℤ} (b : ℤ) (fuel : ℕ)
    (hroot : ev P x = 0) (h : vanishes b fuel P (sepExpr E F p q) = true) : SepAt x E F p q := by
  have hz := vanishes_spec b fuel P _ x hroot h
  simp only [sepExpr, PExpr.eval, ev] at hz
  push_cast at hz
  unfold SepAt
  linarith

/-! ## Centres that are algebraic numbers -/

/-- **Packing with an exact algebraic radius.** If `x`, `E(x)`, `F(x)` are positive and the centres
`(a_i / √E, t_i / √(E * F))` satisfy the two conditions, then the unit circles at those centres form
a packing inside the circle of radius exactly `1 + √x`. -/
theorem packable_of_cert (x : ℝ) (E F : List ℤ) (pts : List (List ℤ × List ℤ))
    (hx : 0 < x) (hE : 0 < ev E x) (hF : 0 < ev F x)
    (hwall : ∀ p ∈ pts, WallAt x E F p) (hsep : pts.Pairwise (SepAt x E F)) :
    Packable (1 + √x) pts.length := by
  have hEF : 0 < ev E x * ev F x := mul_pos hE hF
  rw [add_comm]
  apply packable_of_coords (fun i => ev pts[i].1 x / √(ev E x))
    (fun i => ev pts[i].2 x / √(ev E x * ev F x)) (√x) (Real.sqrt_nonneg x)
  · intro i
    have h := hwall pts[i] (List.getElem_mem _)
    unfold WallAt at h
    rw [div_pow, div_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hEF.le, Real.sq_sqrt hx.le]
    rw [div_add_div _ _ hE.ne' hEF.ne', div_le_iff₀ (mul_pos hE hEF)]
    nlinarith [mul_le_mul_of_nonneg_left h hE.le]
  · have key : ∀ i j : Fin pts.length, i < j →
        (4 : ℝ) ≤ (ev pts[i].1 x / √(ev E x) - ev pts[j].1 x / √(ev E x)) ^ 2
          + (ev pts[i].2 x / √(ev E x * ev F x) - ev pts[j].2 x / √(ev E x * ev F x)) ^ 2 := by
      intro i j hij
      have h := (List.pairwise_iff_getElem.mp hsep) i j i.2 j.2 hij
      unfold SepAt at h
      rw [← sub_div, ← sub_div, div_pow, div_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hEF.le]
      rw [div_add_div _ _ hE.ne' hEF.ne', le_div_iff₀ (mul_pos hE hEF)]
      simp only [Fin.getElem_fin]
      nlinarith [mul_le_mul_of_nonneg_left h hE.le]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · have := key j i h
      nlinarith

/-! ## Existence of the root -/

/-- If the polynomial has opposite signs at the fractions `lo` and `hi`, it has a root in between. -/
theorem exists_root (P : List ℤ) (lo hi : ℚ) (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hs : ((ivq lo lo P).2 < 0 ∧ 0 < (ivq hi hi P).1) ∨ (0 < (ivq lo lo P).1 ∧ (ivq hi hi P).2 < 0)) :
    ∃ x : ℝ, (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) ∧ ev P x = 0 := by
  have hle' : (lo : ℝ) ≤ hi := by exact_mod_cast hle
  obtain ⟨loA, loB⟩ := ivq_spec lo lo (lo : ℝ) h0 le_rfl le_rfl P
  obtain ⟨hiA, hiB⟩ := ivq_spec hi hi (hi : ℝ) (h0.trans hle) le_rfl le_rfl P
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : ((ivq lo lo P).2 : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < (ivq hi hi P).1 := by exact_mod_cast h2
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Icc hle' (continuous_ev P).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (ev P (lo : ℝ)) (ev P (hi : ℝ)) from ⟨by linarith, by linarith⟩)
    exact ⟨x, hx1, hx2, hx⟩
  · have h1' : (0 : ℝ) < (ivq lo lo P).1 := by exact_mod_cast h1
    have h2' : ((ivq hi hi P).2 : ℝ) < 0 := by exact_mod_cast h2
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Icc' hle' (continuous_ev P).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (ev P (hi : ℝ)) (ev P (lo : ℝ)) from ⟨by linarith, by linarith⟩)
    exact ⟨x, hx1, hx2, hx⟩

end CirclePacking
