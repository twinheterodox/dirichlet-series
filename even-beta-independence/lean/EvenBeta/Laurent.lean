module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

/-! The series at infinity of the partial fractions in Section 2.
The variable is `X = 1/t`, and the pair `(i,j)` corresponds to the
fraction `1/(t+j)^(i+1)`. -/

namespace EvenBeta

/-- Contribution of a single fraction to the coefficient of `X^(ν+1)`. -/
def laurentEntry (ν i j : ℕ) : ℤ :=
  if i ≤ ν then (ν.choose i : ℤ) * (-(j : ℤ)) ^ (ν - i) else 0

def laurentCoeff {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (ν : ℕ) : ℤ :=
  ∑ ij, laurentEntry ν ij.1 ij.2 * c ij

/-- Expand a pole of order `i+1` at infinity as
`X^(i+1) / (1 + j*X)^(i+1)`. -/
noncomputable def poleSeries (i j : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (i + 1) *
    PowerSeries.rescale (-(j : ℤ)) (PowerSeries.invOneSubPow ℤ (i + 1)).val

theorem coeff_poleSeries (ν i j : ℕ) :
    PowerSeries.coeff (ν + 1) (poleSeries i j) = laurentEntry ν i j := by
  by_cases hi : i ≤ ν
  · rw [laurentEntry, ite_eq_left hi, poleSeries, PowerSeries.coeff_X_pow_mul']
    simp [show i + 1 ≤ ν + 1 by omega, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      show ν + 1 - (i + 1) = ν - i by omega, Nat.add_sub_of_le hi, mul_comm]
  · rw [laurentEntry, ite_eq_right hi, poleSeries, PowerSeries.coeff_X_pow_mul']
    simp [show ¬i + 1 ≤ ν + 1 by omega]

noncomputable def partialFractionSeries {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) :
    PowerSeries ℤ :=
  ∑ ij, PowerSeries.C (c ij) * poleSeries ij.1 ij.2

theorem coeff_partialFractionSeries {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (ν : ℕ) :
    PowerSeries.coeff (ν + 1) (partialFractionSeries c) = laurentCoeff c ν := by
  simp [partialFractionSeries, laurentCoeff, coeff_poleSeries, mul_comm]

/-- Mathlib's Siegel lemma supplies nonzero coefficients satisfying all the
exact vanishing equations. The quantitative construction in the paper also
imposes simultaneous upper bounds on later coefficients. -/
theorem exists_laurent_vanishing {a n m : ℕ} (hm : 0 < m) (hn : m < a * (n + 1)) :
    ∃ c : Fin a × Fin (n + 1) → ℤ, c ≠ 0 ∧ ∀ ν < m, laurentCoeff c ν = 0 := by
  let A : Matrix (Fin m) (Fin a × Fin (n + 1)) ℤ :=
    fun ν ij ↦ laurentEntry ν ij.1 ij.2
  obtain ⟨c, hc, hAc, _⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by simpa using hn) (by simpa using hm)
  refine ⟨c, hc, fun ν hν ↦ ?_⟩
  have he := congrFun hAc ⟨ν, hν⟩
  simpa only [A, Matrix.mulVec, dotProduct, Pi.zero_apply, laurentCoeff] using he

end EvenBeta
