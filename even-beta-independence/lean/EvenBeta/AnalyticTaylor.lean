module

public import EvenBeta.LocalMultiplicity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul

@[expose] public section

/-! Ordinary Taylor coefficients as a formal power series. This is the
bridge from analytic derivatives of the reflected sums to the rational
Taylor recurrence used for the integer rows. -/

namespace EvenBeta

open Function PowerSeries
open scoped Topology Polynomial

/-- Taylor coefficients of a real function at the indicated real point. -/
noncomputable def analyticTaylor (x : ℝ) (f : ℝ → ℝ) : PowerSeries ℝ :=
  mk fun k ↦ iteratedDeriv k f x / (k.factorial : ℝ)

@[simp] theorem coeff_analyticTaylor (x : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    coeff k (analyticTaylor x f) = iteratedDeriv k f x / (k.factorial : ℝ) := coeff_mk _ _

@[simp] theorem constantCoeff_analyticTaylor (x : ℝ) (f : ℝ → ℝ) :
    constantCoeff (analyticTaylor x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_analyticTaylor]
  simp

theorem analyticTaylor_congr {x : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    analyticTaylor x f = analyticTaylor x g := by
  ext k
  rw [coeff_analyticTaylor, coeff_analyticTaylor, h.iteratedDeriv_eq]

theorem analyticTaylor_deriv (x : ℝ) (f : ℝ → ℝ) :
    analyticTaylor x (deriv f) = derivative (analyticTaylor x f) := by
  ext k
  rw [coeff_derivative, coeff_analyticTaylor, coeff_analyticTaylor, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem analyticTaylor_add {x : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) :
    analyticTaylor x (fun z ↦ f z + g z) = analyticTaylor x f + analyticTaylor x g := by
  ext k
  rw [map_add, coeff_analyticTaylor, coeff_analyticTaylor, coeff_analyticTaylor,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylor_sub {x : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) :
    analyticTaylor x (fun z ↦ f z - g z) = analyticTaylor x f - analyticTaylor x g := by
  ext k
  rw [map_sub, coeff_analyticTaylor, coeff_analyticTaylor, coeff_analyticTaylor,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylor_mul {x : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) :
    analyticTaylor x (fun z ↦ f z * g z) = analyticTaylor x f * analyticTaylor x g := by
  ext k
  simp only [coeff_analyticTaylor, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (Finset.mem_range_succ_iff.mp hi)]
  field_simp [Nat.factorial_ne_zero]

private theorem iteratedDeriv_polynomial (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun z ↦ p.eval z) = fun z ↦ ((Polynomial.derivative^[k]) p).eval z := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have hd : deriv (fun z ↦ p.eval z) = fun z ↦ p.derivative.eval z := by
      funext z
      exact Polynomial.deriv p
    rw [iteratedDeriv_succ', hd, ih, Function.iterate_succ_apply]

theorem analyticTaylor_polynomial (x : ℝ) (p : ℝ[X]) :
    analyticTaylor x (fun z ↦ p.eval z) = seriesAt x p := by
  ext k
  rw [coeff_analyticTaylor, iteratedDeriv_polynomial, seriesAt_apply, Polynomial.coeff_coe,
    Polynomial.taylor_coeff, ← Polynomial.factorial_smul_hasseDeriv]
  change Polynomial.evalRingHom x (k.factorial • Polynomial.hasseDeriv k p) / _ = _
  rw [map_nsmul (Polynomial.evalRingHom x), nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

end EvenBeta
