module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Integrals.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Interfaces
public import Beta38.Analytic.Cert.Fast
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real Set MeasureTheory intervalIntegral
open Beta38.Analytic

def lg (y x : ℝ) : ℝ := Real.log ‖zPt y + (x : ℂ)‖

lemma zPt_re (y : ℝ) : (zPt y).re = 1 + 6 * y := by simp [zPt, eta]
lemma zPt_im (y : ℝ) : (zPt y).im = y := by simp [zPt, eta]

lemma lg_eq (y x : ℝ) : lg y x = Real.log ((1 + 6 * y + x) ^ 2 + y ^ 2) / 2 := by
  unfold lg
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
  simp [zPt_re, zPt_im]

def Jf (u y : ℝ) : ℝ := u * (Real.log (u ^ 2 + y ^ 2) / 2 - 1) + y * Real.arctan (u / y)

lemma hasDerivAt_Jf {u y : ℝ} (h : y ≠ 0 ∨ u ≠ 0) :
    HasDerivAt (fun v => Jf v y) (Real.log (u ^ 2 + y ^ 2) / 2) u := by
  have hq : u ^ 2 + y ^ 2 ≠ 0 := by rcases h with h | h <;> positivity
  have h1 : HasDerivAt (fun v => v ^ 2 + y ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (y ^ 2)
  have h2 := ((h1.log hq).div_const 2).sub_const 1
  have h3 := (hasDerivAt_id u).mul h2
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hu : u ≠ 0 := h.resolve_left (by simp)
    have : (fun v => Jf v 0) = fun v => id v * (Real.log (v ^ 2 + 0 ^ 2) / 2 - 1) := by
      funext v; simp [Jf]
    rw [this]
    convert h3 using 1
    simp only [id]
    field_simp
    ring
  · have h4 : HasDerivAt (fun v => y * Real.arctan (v / y))
        (y * (1 / (1 + (u / y) ^ 2) * (1 / y))) u := by
      have := ((hasDerivAt_id u).div_const y).arctan.const_mul y
      simpa using this
    have h5 : HasDerivAt (fun v => Jf v y) _ u := h3.add h4
    convert h5 using 1
    simp only [id]
    have hy2 : (0 : ℝ) < y ^ 2 := by positivity
    have h6 : (1 : ℝ) + (u / y) ^ 2 = (u ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
    rw [h6]
    field_simp
    ring

def Iint (a y : ℝ) : ℝ := ∫ x in (-a)..a, lg y x

lemma lg_zero (x : ℝ) : lg 0 x = Real.log (x + 1) := by
  rw [lg_eq]
  have : (1 + 6 * (0 : ℝ) + x) ^ 2 + 0 ^ 2 = (x + 1) ^ 2 := by ring
  rw [this, Real.log_pow]; push_cast; ring

lemma lg_continuous {y : ℝ} (hy : 0 < y) : Continuous (lg y) := by
  have : lg y = fun x => Real.log ((1 + 6 * y + x) ^ 2 + y ^ 2) / 2 := funext (lg_eq y)
  rw [this]
  refine Continuous.div_const (Continuous.log (by fun_prop) (fun x => by positivity)) 2

lemma lg_intervalIntegrable {y : ℝ} (hy : 0 ≤ y) (p q : ℝ) :
    IntervalIntegrable (lg y) volume p q := by
  rcases hy.lt_or_eq with hy | hy
  · exact (lg_continuous hy).intervalIntegrable p q
  · subst hy
    have : lg 0 = fun x => Real.log (x + 1) := funext lg_zero
    rw [this]
    have h := (intervalIntegral.intervalIntegrable_log' (a := p + 1) (b := q + 1)).comp_add_right 1
    simpa using h

theorem Iint_closed {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : 0 < y ∨ a < 1) :
    Iint a y = Jf (1 + 6 * y + a) y - Jf (1 + 6 * y - a) y := by
  have hderiv : ∀ x ∈ uIcc (-a) a,
      HasDerivAt (fun x => Jf (1 + 6 * y + x) y) (lg y x) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hne : y ≠ 0 ∨ 1 + 6 * y + x ≠ 0 := by
      rcases h with h | h
      · exact Or.inl h.ne'
      · right; have := hx.1; nlinarith
    have hc := (hasDerivAt_Jf hne).comp x ((hasDerivAt_id x).const_add (1 + 6 * y))
    rw [lg_eq, ← mul_one (Real.log ((1 + 6 * y + x) ^ 2 + y ^ 2) / 2)]
    exact hc
  unfold Iint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (lg_intervalIntegrable hy _ _)]
  ring_nf

lemma lg_mono {x y y' : ℝ} (hx : -1 < x) (hy : 0 ≤ y) (hyy : y ≤ y') : lg y x ≤ lg y' x := by
  rw [lg_eq, lg_eq]
  have h0 : 0 < 1 + 6 * y + x := by linarith
  have h1 : (1 + 6 * y + x) ^ 2 + y ^ 2 ≤ (1 + 6 * y' + x) ^ 2 + y' ^ 2 := by nlinarith
  have := Real.log_le_log (by positivity) h1
  linarith

lemma integral_lg_mono {p q y y' : ℝ} (hp : -1 ≤ p) (hpq : p ≤ q) (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∫ x in p..q, lg y x ≤ ∫ x in p..q, lg y' x :=
  intervalIntegral.integral_mono_on_of_le_Ioo hpq (lg_intervalIntegrable hy p q)
    (lg_intervalIntegrable (hy.trans hyy) p q) (fun x hx => lg_mono (by linarith [hx.1]) hy hyy)

lemma Iint_mono {a y y' : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) (hyy : y ≤ y') :
    Iint a y ≤ Iint a y' :=
  integral_lg_mono (by linarith) (by linarith) hy hyy

def astar : ℝ := 557 / 1000

def Aof (y : ℝ) : ℝ := 5 * (Iint 1 y - Iint astar y)

def Bof (y : ℝ) : ℝ := (∑ i, Iint (alpha i) y) - 5 * Iint astar y

lemma Gfun_eq (y : ℝ) : Gfun y = Sconst + Aof y - Bof y := by
  unfold Gfun Aof Bof Iint lg; ring

lemma Iint_one_sub (y : ℝ) (hy : 0 ≤ y) :
    Iint 1 y - Iint astar y = (∫ x in (-1)..(-astar), lg y x) + ∫ x in astar..1, lg y x := by
  unfold Iint
  have h1 := intervalIntegral.integral_add_adjacent_intervals (lg_intervalIntegrable hy (-1) (-astar))
    (lg_intervalIntegrable hy (-astar) astar)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (lg_intervalIntegrable hy (-1) astar)
    (lg_intervalIntegrable hy astar 1)
  linarith

theorem Aof_mono {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') : Aof y ≤ Aof y' := by
  unfold Aof
  rw [Iint_one_sub y hy, Iint_one_sub y' (hy.trans hyy)]
  have h1 := integral_lg_mono (p := -1) (q := -astar) le_rfl (by norm_num [astar]) hy hyy
  have h2 := integral_lg_mono (p := astar) (q := 1) (by norm_num [astar]) (by norm_num [astar]) hy hyy
  linarith

lemma alpha_nonneg (i : Fin 34) : 0 ≤ alpha i := by unfold alpha; positivity

lemma alpha_le_one (i : Fin 34) : alpha i ≤ 1 := by
  unfold alpha
  have : profileA i ≤ 1000 := by fin_cases i <;> decide
  rw [div_le_one (by norm_num)]; exact_mod_cast this

lemma alpha_lt_one (i : Fin 34) : alpha i < 1 := by
  unfold alpha
  have : profileA i < 1000 := by fin_cases i <;> decide
  rw [div_lt_one (by norm_num)]; exact_mod_cast this

lemma alpha_012 : alpha 0 = astar ∧ alpha 1 = astar ∧ alpha 2 = astar ∧ alpha 3 = astar ∧ alpha 4 = astar := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [alpha, astar, profileA]

theorem Bof_mono {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') : Bof y ≤ Bof y' := by
  unfold Bof
  set d : Fin 34 → ℝ := fun i => Iint (alpha i) y' - Iint (alpha i) y
  have hd : ∀ i, 0 ≤ d i := fun i => by
    have := Iint_mono (alpha_nonneg i) (alpha_le_one i) hy hyy; simp only [d]; linarith
  have hsub : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 34)), d i ≤ ∑ i, d i :=
    Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun i _ _ => hd i)
  have h3 : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 34)), d i = 5 * (Iint astar y' - Iint astar y) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := alpha_012
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [d, h0, h1, h2, h3, h4]; ring
  have hsum : ∑ i, d i = (∑ i, Iint (alpha i) y') - ∑ i, Iint (alpha i) y := by
    simp only [d, Finset.sum_sub_distrib]
  linarith

end Beta38.Analytic.CE
