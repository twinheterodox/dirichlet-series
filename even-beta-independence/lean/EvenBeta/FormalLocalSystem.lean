module

public import EvenBeta.LocalSolution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Verify that the recurrence used to clear the Taylor denominators
solves the shifted differential system of Sections 3 and 4. The formal
coordinate is `u = z + 1`. -/

namespace EvenBeta

open PowerSeries

private def eta : PowerSeries ℚ := mk fun k ↦ (etaNumerator k : ℚ) / 4 ^ k

private theorem eta_recurrence (k : ℕ) :
    (k + 1 : ℚ) * coeff (k + 1) eta = ((k : ℚ) + 1 / 2) * coeff k eta := by
  have h : ((k : ℚ) + 1) * ((Nat.centralBinom (k + 1) : ℕ) : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [eta, coeff_mk, etaNumerator, Int.cast_natCast, Nat.centralBinom_eq_two_mul_choose] at *
  rw [pow_succ]
  calc
    _ = (((k : ℚ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) /
        ((4 : ℚ) ^ k * 4) := by ring
    _ = _ := by rw [h]; ring

private theorem eta_const : constantCoeff eta = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [eta, etaNumerator]

private theorem eta_derivative : (1 - X) * derivative eta = C (1 / 2 : ℚ) * eta := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_C_mul]
  cases k with
  | zero =>
    simp only [coeff_zero_X_mul, sub_zero, Nat.cast_zero, zero_add]
    have h := eta_recurrence 0
    push_cast at h
    simpa using h
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    have h := eta_recurrence (k + 1)
    push_cast at h
    linear_combination h

private theorem eta_sq : (1 - X) * eta ^ 2 = 1 := by
  apply derivative.ext
  · have hC : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C, ← map_mul]
      norm_num
    calc
      _ = 2 * eta * ((1 - X) * derivative eta) - eta ^ 2 := by
        simp only [Derivation.leibniz, map_sub, derivative_one, derivative_X, zero_sub,
          derivative_pow, Nat.cast_ofNat, smul_eq_mul]
        norm_num
        ring
      _ = (2 * C (1 / 2 : ℚ)) * eta ^ 2 - eta ^ 2 := by rw [eta_derivative]; ring
      _ = _ := by rw [hC, one_mul, sub_self, derivative_one]
  · simp [eta_const]

/-- Formal integration with constant term zero. The denominator `k` is
the degree of the output coefficient. -/
private noncomputable def integral (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun k ↦ if k = 0 then 0 else coeff (k - 1) f / (k : ℚ)

private theorem constantCoeff_integral (f : PowerSeries ℚ) : constantCoeff (integral f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [integral]

private theorem derivative_integral (f : PowerSeries ℚ) : derivative (integral f) = f := by
  ext k
  rw [coeff_derivative, integral, coeff_mk, ite_eq_right (Nat.succ_ne_zero k),
    Nat.add_sub_cancel, Nat.cast_add_one, div_mul_cancel₀ _ (by positivity)]

private def factorSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  mk fun k ↦ (a k : ℚ) / (4 : ℚ) ^ k

private theorem coeff_integral_mul (a : ℕ → ℤ) (f : ℕ → ℚ) (k : ℕ) :
    coeff k (integral (mk f * factorSeries a)) = integrateSeries a f k := by
  cases k with
  | zero => simp [integral, integrateSeries]
  | succ k =>
    rw [integral, coeff_mk, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [factorSeries, integrateSeries, mul_comm]

private def gaugedColumn (row col : ℕ) : PowerSeries ℚ := mk (gaugedCoeff col row)

private theorem gaugedColumn_zero (col : ℕ) :
    gaugedColumn 0 col = C (if col = 0 then 1 else 0) := by
  ext k
  simp only [gaugedColumn, coeff_mk, gaugedCoeff, initialCoeff, coeff_C]
  by_cases h : k = 0 <;> simp [h, eq_comm]

private theorem derivative_gaugedColumn_succ (row col : ℕ) :
    derivative (gaugedColumn (row + 1) col) =
      gaugedColumn row col *
        factorSeries (if row = 0 then firstLinkNumerator else geometricNumerator) := by
  have he : gaugedColumn (row + 1) col =
      C (if row + 1 = col then 1 else 0) +
        integral (gaugedColumn row col *
          factorSeries (if row = 0 then firstLinkNumerator else geometricNumerator)) := by
    ext k
    simp only [gaugedColumn, coeff_mk, gaugedCoeff, map_add, coeff_C, coeff_integral_mul,
      initialCoeff]
    by_cases h : k = 0 <;> simp [h]
  rw [he, map_add, derivative_C, derivative_integral, zero_add]

private theorem factorSeries_geometric : factorSeries geometricNumerator = mk 1 := by
  ext k
  rw [factorSeries, coeff_mk, coeff_mk, geometricNumerator, Int.cast_pow]
  simp

/-- The series for `1/(1-u/2)`. -/
noncomputable def geomHalf : PowerSeries ℚ := rescale (1 / 2 : ℚ) (mk 1)

theorem geomHalf_inverse : (1 - C (1 / 2 : ℚ) * X) * geomHalf = 1 := by
  have h := congrArg (rescale (1 / 2 : ℚ)) (mk_one_mul_one_sub_eq_one ℚ)
  simpa only [map_mul, map_sub, map_one, rescale_X, geomHalf, mul_comm] using h

private theorem factorSeries_firstLink : factorSeries firstLinkNumerator = -(eta * geomHalf) := by
  ext k
  rw [factorSeries, coeff_mk, map_neg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [firstLinkNumerator, Int.cast_neg, neg_div, neg_inj, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Finset.sum_div, eta, coeff_mk, geomHalf, coeff_rescale,
    Pi.one_apply, mul_one]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (4 : ℚ) ^ k = (4 : ℚ) ^ j * (4 : ℚ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hratio : (2 : ℚ) ^ (k - j) / (4 : ℚ) ^ (k - j) =
      (1 / 2 : ℚ) ^ (k - j) := by rw [← div_pow]; norm_num
  rw [he]
  calc
    _ = (etaNumerator j : ℚ) / (4 : ℚ) ^ j *
        ((2 : ℚ) ^ (k - j) / (4 : ℚ) ^ (k - j)) := by ring
    _ = _ := by rw [hratio]

/-- The formal Taylor series of one entry of the normalized fundamental
matrix at the evaluation point. -/
def fundamentalSeries (row col : ℕ) : PowerSeries ℚ := mk (fundamentalCoeff row col)

private theorem fundamentalSeries_zero (col : ℕ) :
    fundamentalSeries 0 col = gaugedColumn 0 col := by
  ext k
  simp [fundamentalSeries, fundamentalCoeff, gaugedColumn]

private theorem fundamentalSeries_succ (row col : ℕ) :
    fundamentalSeries (row + 1) col = gaugedColumn (row + 1) col * eta := by
  ext k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [fundamentalSeries, fundamentalCoeff, gaugedColumn, eta, mul_comm]

private theorem gaugedColumn_const (row col : ℕ) :
    constantCoeff (gaugedColumn row col) = if row = col then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff, gaugedColumn, coeff_mk]
  cases row <;> simp [gaugedCoeff, initialCoeff, integrateSeries]

theorem fundamentalSeries_const (row col : ℕ) :
    constantCoeff (fundamentalSeries row col) = if row = col then 1 else 0 := by
  cases row with
  | zero => rw [fundamentalSeries_zero, gaugedColumn_const]
  | succ row =>
    rw [fundamentalSeries_succ, map_mul, eta_const, mul_one, gaugedColumn_const]

theorem derivative_fundamentalSeries_zero (col : ℕ) :
    derivative (fundamentalSeries 0 col) = 0 := by
  rw [fundamentalSeries_zero, gaugedColumn_zero, derivative_C]

theorem derivative_fundamentalSeries_succ_succ (row col : ℕ) :
    (1 - X) * derivative (fundamentalSeries (row + 2) col) =
      C (1 / 2 : ℚ) * fundamentalSeries (row + 2) col + fundamentalSeries (row + 1) col := by
  rw [show row + 2 = row + 1 + 1 by omega, fundamentalSeries_succ, fundamentalSeries_succ,
    Derivation.leibniz, derivative_gaugedColumn_succ]
  simp only [Nat.succ_ne_zero, ite_false, factorSeries_geometric, smul_eq_mul]
  have hg := mk_one_mul_one_sub_eq_one ℚ
  calc
    _ = (gaugedColumn (row + 1 + 1) col) * ((1 - X) * derivative eta) +
        ((mk 1 : PowerSeries ℚ) * (1 - X)) * (gaugedColumn (row + 1) col * eta) := by ring
    _ = _ := by rw [eta_derivative, hg, one_mul]; ring

theorem derivative_fundamentalSeries_one (col : ℕ) :
    (1 - C (1 / 2 : ℚ) * X) * ((1 - X) * derivative (fundamentalSeries 1 col)) =
      (1 - C (1 / 2 : ℚ) * X) * C (1 / 2 : ℚ) * fundamentalSeries 1 col -
        fundamentalSeries 0 col := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fundamentalSeries_succ, fundamentalSeries_zero,
    Derivation.leibniz, derivative_gaugedColumn_succ]
  simp only [ite_true, factorSeries_firstLink, smul_eq_mul]
  calc
    _ = (1 - C (1 / 2 : ℚ) * X) * gaugedColumn (0 + 1) col * ((1 - X) * derivative eta) -
        (gaugedColumn 0 col * ((1 - X) * eta ^ 2)) *
          ((1 - C (1 / 2 : ℚ) * X) * geomHalf) := by ring
    _ = _ := by rw [eta_derivative, eta_sq, geomHalf_inverse, mul_one, mul_one]; ring

/-- The solution with prescribed initial values in the local coordinate. -/
noncomputable def solutionWithInitial {d : ℕ} (x : Fin d → ℚ) (row : ℕ) : PowerSeries ℚ :=
  ∑ col, C (x col) * fundamentalSeries row col

theorem solutionWithInitial_const {d : ℕ} (x : Fin d → ℚ) (row : Fin d) :
    constantCoeff (solutionWithInitial x row.val) = x row := by
  simp only [solutionWithInitial, map_sum, map_mul, constantCoeff_C, fundamentalSeries_const,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single row]
  · simp
  · intro j _ hj
    have hj' : row.val ≠ j.val := fun he ↦ hj (Fin.ext he).symm
    simp [hj']
  · simp

/-- Formal branch of `-log(z)` chosen with value zero at the evaluation
point. Only its derivative is needed for the local solution family. -/
@[no_expose] noncomputable def shiftedLog : PowerSeries ℚ := integral (mk 1)

@[simp] theorem constantCoeff_shiftedLog : constantCoeff shiftedLog = 0 :=
  constantCoeff_integral _

@[simp] theorem derivative_shiftedLog : derivative shiftedLog = mk 1 :=
  derivative_integral _

theorem derivative_solutionWithInitial_zero {d : ℕ} (x : Fin d → ℚ) :
    derivative (solutionWithInitial x 0) = 0 := by
  simp [solutionWithInitial, Derivation.leibniz, smul_eq_mul, derivative_fundamentalSeries_zero]

theorem derivative_solutionWithInitial_succ_succ {d : ℕ} (x : Fin d → ℚ) (row : ℕ) :
    derivative (solutionWithInitial x (row + 2)) =
      derivative shiftedLog * solutionWithInitial x (row + 1) +
        (C (1 / 2 : ℚ) * derivative shiftedLog) * solutionWithInitial x (row + 2) := by
  have h (i : Fin d) :
      derivative (fundamentalSeries (row + 2) i) =
        (mk 1 : PowerSeries ℚ) * fundamentalSeries (row + 1) i +
          (C (1 / 2 : ℚ) * mk 1) * fundamentalSeries (row + 2) i := by
    have he := congrArg ((mk 1 : PowerSeries ℚ) * ·) (derivative_fundamentalSeries_succ_succ row i)
    rw [← mul_assoc, mk_one_mul_one_sub_eq_one, one_mul, mul_add] at he
    rw [he]
    ring
  simp only [solutionWithInitial, map_sum, Derivation.leibniz, smul_eq_mul, derivative_C,
    mul_zero, add_zero, derivative_shiftedLog]
  simp only [h, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem derivative_solutionWithInitial_one {d : ℕ} (x : Fin d → ℚ) :
    derivative (solutionWithInitial x 1) =
      (C (1 / 2 : ℚ) * derivative shiftedLog) * solutionWithInitial x 1 -
        (derivative shiftedLog * geomHalf) * solutionWithInitial x 0 := by
  have h (i : Fin d) :
      derivative (fundamentalSeries 1 i) =
        (C (1 / 2 : ℚ) * mk 1) * fundamentalSeries 1 i -
          ((mk 1 : PowerSeries ℚ) * geomHalf) * fundamentalSeries 0 i := by
    have he := congrArg (((mk 1 : PowerSeries ℚ) * geomHalf) * ·)
      (derivative_fundamentalSeries_one i)
    have hcancel : (mk 1 : PowerSeries ℚ) * geomHalf * (1 - C (1 / 2 : ℚ) * X) * (1 - X) = 1 := by
      calc
        _ = ((mk 1 : PowerSeries ℚ) * (1 - X)) * ((1 - C (1 / 2 : ℚ) * X) * geomHalf) := by ring
        _ = _ := by rw [mk_one_mul_one_sub_eq_one, geomHalf_inverse, one_mul]
    have h₁ : (mk 1 : PowerSeries ℚ) * geomHalf * (1 - C (1 / 2 : ℚ) * X) = mk 1 := by
      rw [mul_assoc, mul_comm geomHalf, geomHalf_inverse, mul_one]
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_sub, ← mul_assoc, ← mul_assoc, h₁] at he
    rw [he]
    ring
  simp only [solutionWithInitial, map_sum, Derivation.leibniz, smul_eq_mul, derivative_C,
    mul_zero, add_zero, derivative_shiftedLog]
  simp only [h, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end EvenBeta
