module

public import EvenBeta.Rows
public import EvenBeta.LocalCoeffBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! Bounds for the integer coefficient rows. Expanding a polynomial
around `-1` costs at most a power of 2 in its degree. The normalized
formal solution only contributes polynomial growth in the derivative
index, so that loss does not affect the exponential rate. -/

namespace EvenBeta

open Polynomial
open scoped Polynomial

private theorem abs_coeff_shifted_power_le (j k : ℕ) :
    |((X - 1 : ℤ[X]) ^ j).coeff k| ≤ (2 : ℤ) ^ j := by
  rw [show X - 1 = X + C (-1 : ℤ) by simp [sub_eq_add_neg], coeff_X_add_C_pow, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast Nat.choose_le_two_pow j k

/-- Coefficients of a polynomial row expressed in the local coordinate. -/
noncomputable def shiftedRowCoeff {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) (i : Fin (a + h + 1)) (k : ℕ) : ℤ :=
  ((derivativeRow c M p i).comp (X - 1)).coeff k

theorem abs_shiftedRowCoeff_le {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) (i : Fin (a + h + 1)) (k : ℕ)
    {L : ℤ} (hL : 0 ≤ L) (hc : ∀ ij, |c ij| ≤ L) :
    |shiftedRowCoeff c M p i k| ≤
      (((i.val - p).ascFactorial p : ℕ) : ℤ) * ((n : ℤ) + 1) * L * 2 ^ (M + n) := by
  unfold shiftedRowCoeff derivativeRow
  split
  · rename_i hi
    let aIdx : Fin a := ⟨i.val - p - 1, by omega⟩
    let F : ℤ := (-1 : ℤ) ^ p * ((i.val - p).ascFactorial p : ℤ)
    have hf : |F| = ((i.val - p).ascFactorial p : ℤ) := by
      simp [F, abs_mul, abs_pow]
    change |(((C F * X ^ M * polePolynomial c aIdx).comp (X - 1)).coeff k)| ≤ _
    have he : ((C F * X ^ M * polePolynomial c aIdx).comp (X - 1)) =
        C F * ∑ j : Fin (n + 1), C (c (aIdx, j)) * (X - 1) ^ (M + j.val) := by
      rw [mul_comp, mul_comp, C_comp, pow_comp, X_comp, polePolynomial, sum_comp, mul_assoc,
        Finset.mul_sum]
      apply congrArg (C F * ·)
      apply Finset.sum_congr rfl
      intro j _
      rw [monomial_comp, pow_add]
      ring
    rw [he, coeff_C_mul, abs_mul, hf]
    let f (j : Fin (n + 1)) : ℤ :=
      (C (c (aIdx, j)) * (X - 1) ^ (M + j.val)).coeff k
    have hs : |∑ j, f j| ≤
        ((n : ℤ) + 1) * (L * 2 ^ (M + n)) := by
      calc
        _ ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (n + 1), L * 2 ^ (M + n) := by
          apply Finset.sum_le_sum
          intro j _
          dsimp only [f]
          rw [coeff_C_mul, abs_mul]
          have hj : (2 : ℤ) ^ (M + j.val) ≤ 2 ^ (M + n) :=
            pow_le_pow_right₀ (by decide) (by have := j.isLt; omega)
          exact mul_le_mul (hc (aIdx, j)) ((abs_coeff_shifted_power_le _ _).trans hj)
            (abs_nonneg _) hL
        _ = _ := by simp
    simpa only [mul_assoc, f, finsetSum_coeff] using
      mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg ((i.val - p).ascFactorial p))
  · simp [zero_comp, mul_nonneg, hL]

theorem abs_rowProductCoeff_le {d : ℕ} (c : Fin (d + 1) → ℕ → ℤ) (col k : ℕ)
    {B : ℚ} (hB : 0 ≤ B) (hc : ∀ i j, |(c i j : ℚ)| ≤ B) :
    |rowProductCoeff c col k| ≤ (d + 1 : ℚ) * (k + 1 : ℚ) ^ 2 * B := by
  unfold rowProductCoeff
  calc
    _ ≤ ∑ i : Fin (d + 1), |∑ j ∈ Finset.range (k + 1),
        (c i (k - j) : ℚ) * fundamentalCoeff i col j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (d + 1), ∑ _ ∈ Finset.range (k + 1), B * (k + 1 : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      have hj' : (j + 1 : ℚ) ≤ (k + 1 : ℚ) := by
        exact_mod_cast Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hj)
      exact mul_le_mul (hc i _) ((abs_fundamentalCoeff_le i col j).trans hj') (abs_nonneg _) hB
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The integer row obtained by applying the denominator multiplier. -/
noncomputable def integerRowCoeff {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p col k : ℕ) : ℤ :=
  (((scaledDelta (a + h) k : ℚ) *
    rowProductCoeff (d := a + h) (shiftedRowCoeff c M p) col k)).num

theorem cast_integerRowCoeff {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p col k : ℕ) :
    (integerRowCoeff (h := h) c M p col k : ℚ) =
      (scaledDelta (a + h) k : ℚ) * rowProductCoeff (d := a + h)
        (shiftedRowCoeff c M p) col k := by
  obtain ⟨z, hz⟩ := shiftedRow_scaled_integer (h := h) c M p col k
  unfold integerRowCoeff shiftedRowCoeff
  rw [hz, Rat.num_intCast]

end EvenBeta
