module

public import EvenBeta.LocalSolution
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-! The coefficient polynomials and finite corrections of Section 3.
The series coefficients of the shifted polynomial row are integers, so
the denominator theorem applies to their product with the local solution. -/

namespace EvenBeta

open Polynomial
open scoped Polynomial

/-- The coefficients of one pole order, with `i` indexing order `i+1`. -/
noncomputable def polePolynomial {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (i : Fin a) : ℤ[X] :=
  ∑ j : Fin (n + 1), monomial j (c (i, j))

theorem natDegree_polePolynomial_le {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (i : Fin a) : (polePolynomial c i).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

/-- The row for the `p`th derivative of the partial fractions, with column
`i` multiplying the reflected function of order `i`. -/
noncomputable def derivativeRow {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p : ℕ)
    (i : Fin (a + h + 1)) : ℤ[X] :=
  if hi : p < i.val ∧ i.val ≤ p + a then
    C ((-1 : ℤ) ^ p * ((i.val - p).ascFactorial p : ℤ)) *
      X ^ M * polePolynomial c ⟨i.val - p - 1, by omega⟩
  else 0

theorem natDegree_derivativeRow_le {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) (i : Fin (a + h + 1)) : (derivativeRow c M p i).natDegree ≤ M + n := by
  unfold derivativeRow
  split
  · rw [mul_assoc]
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le_of_le (natDegree_X_pow_le _) (natDegree_polePolynomial_le c _)
  · simp

/-- The correction from reindexing both tails of a single partial fraction.
The global coefficient and the rising factorial multiply this polynomial
in the full tail identity. -/
noncomputable def tailCorrection (M j s : ℕ) : ℚ[X] :=
  -(∑ l ∈ Finset.range (M + j),
    monomial (M + j - l - 1) (((l : ℚ) + 1 / 2) ^ s)⁻¹) +
    C ((-1 : ℚ) ^ s) * ∑ l ∈ Finset.range (M - j),
      monomial (M + j + l) (((l : ℚ) + 1 / 2) ^ s)⁻¹

theorem natDegree_tailCorrection_le {M j : ℕ} (hj : j ≤ M) (s : ℕ) :
    (tailCorrection M j s).natDegree ≤ 2 * M - 1 := by
  unfold tailCorrection
  refine (natDegree_add_le_of_le (m := 2 * M - 1) (n := 2 * M - 1) ?_ ?_).trans
    (max_self _).le
  · rw [natDegree_neg]
    apply natDegree_sum_le_of_forall_le
    intro l hl
    have := Finset.mem_range.mp hl
    exact (natDegree_monomial_le _).trans (by omega)
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro l hl
    have := Finset.mem_range.mp hl
    exact (natDegree_monomial_le _).trans (by omega)

/-- The denominator bound after multiplying the normalized local solution
by the row of polynomials shifted to the coordinate `u = z + 1`. -/
theorem shiftedRow_scaled_integer {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p col k : ℕ) :
    ∃ z : ℤ, (scaledDelta (a + h) k : ℚ) *
      rowProductCoeff (d := a + h)
        (fun i j ↦ ((derivativeRow c M p i).comp (X - 1)).coeff j) col k =
        (z : ℚ) :=
  rowProductCoeff_scaled_integer _ col k

/-- Multiply a polynomial row by a column of the local solution in the
formal power series ring. The polynomials are in the local variable. -/
noncomputable def localRowProduct {d : ℕ} (c : Fin (d + 1) → ℤ[X]) (col : ℕ) :
    PowerSeries ℚ :=
  ∑ i : Fin (d + 1), PowerSeries.mk (fundamentalCoeff i col) *
    ((c i).map (Int.castRingHom ℚ) : ℚ[X])

theorem coeff_localRowProduct {d : ℕ} (c : Fin (d + 1) → ℤ[X]) (col k : ℕ) :
    PowerSeries.coeff k (localRowProduct c col) =
      rowProductCoeff (fun i j ↦ (c i).coeff j) col k := by
  simp only [localRowProduct, rowProductCoeff, map_sum, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [mul_comm]

/-- Formal constant term of a derivative, after dividing by the factorial
and clearing denominators. A correction of degree less than the derivative
order contributes no constant term. -/
theorem formal_derivative_scaled_integer {d : ℕ} (c : Fin (d + 1) → ℤ[X])
    (V : ℚ[X]) (col k : ℕ) (hV : V.natDegree < k) :
    ∃ z : ℤ, (scaledDelta d k : ℚ) *
      (PowerSeries.constantCoeff
        ((PowerSeries.derivative (R := ℚ))^[k] ((V : PowerSeries ℚ) + localRowProduct c col)) /
        (k.factorial : ℚ)) = (z : ℚ) := by
  rw [PowerSeries.constantCoeff_iterate_derivative, map_add, Polynomial.coeff_coe,
    coeff_eq_zero_of_natDegree_lt hV, zero_add, coeff_localRowProduct,
    mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero)]
  exact rowProductCoeff_scaled_integer _ col k

end EvenBeta
