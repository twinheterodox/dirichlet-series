module

public import EvenBeta.CommonRowFamily
public import EvenBeta.FormalLocalSystem

@[expose] public section

/-! A family of rational local solutions in the coordinate `u=z+1`.
The first coordinates are obtained from the auxiliary exponential.
Indexing the columns by the position of their first nonzero entry
normalizes the initial block to the identity. -/

namespace EvenBeta

open PowerSeries

noncomputable def localExp : PowerSeries (PowerSeries ℚ) := familyExp shiftedLog

private theorem derivative_coeff_localExp_succ (k : ℕ) :
    derivative (coeff (k + 1) localExp) = derivative shiftedLog * coeff k localExp := by
  have he := congrArg (coeff (k + 1)) (coefficientDerivative_familyExp derivative shiftedLog)
  simpa only [localExp, coeff_coefficientDerivative, coeff_succ_X_mul, coeff_C_mul] using he

private theorem derivative_coeff_localExp_zero : derivative (coeff 0 localExp) = 0 := by
  have he := congrArg (coeff 0) (coefficientDerivative_familyExp derivative shiftedLog)
  simpa only [localExp, coeff_coefficientDerivative, coeff_zero_eq_constantCoeff, map_mul,
    constantCoeff_X, zero_mul] using he

private theorem constantCoeff_coeff_localExp (k : ℕ) :
    constantCoeff (coeff k localExp) = if k = 0 then 1 else 0 := by
  simp only [localExp, familyExp, coeff_rescale, coeff_exp,
    map_mul, map_pow, constantCoeff_shiftedLog, PowerSeries.algebraMap_apply, constantCoeff_C,
    Algebra.algebraMap_self_apply]
  cases k <;> simp

/-- The column whose first nonzero initial entry lies at position `j`. -/
noncomputable def ordinaryLocalFamily {d : ℕ} (h : ℕ) (x : Fin d → ℚ) (i j : ℕ) :
    PowerSeries ℚ :=
  if i ≤ h then
    if j ≤ i then coeff (i - j) localExp else 0
  else
    coeff (h - j) (localExp * shiftedFamily (solutionWithInitial x) (i - h - 1))

theorem initial_ordinaryLocalFamily {d : ℕ} (h : ℕ) (x : Fin d → ℚ) {i j : ℕ} (hi : i ≤ h) :
    constantCoeff (ordinaryLocalFamily h x i j) = if i = j then 1 else 0 := by
  rw [ordinaryLocalFamily, ite_eq_left hi]
  by_cases hj : j ≤ i
  · rw [ite_eq_left hj, constantCoeff_coeff_localExp]
    simp only [show i - j = 0 ↔ i = j by omega]
  · rw [ite_eq_right hj, map_zero, ite_eq_right (by omega)]

theorem derivative_ordinaryLocalFamily_zero {d : ℕ} (h : ℕ) (x : Fin d → ℚ) (j : ℕ) :
    derivative (ordinaryLocalFamily h x 0 j) = 0 := by
  cases j with
  | zero => simpa only [ordinaryLocalFamily, Nat.zero_le, ite_true, Nat.zero_sub] using
      derivative_coeff_localExp_zero
  | succ j => simp [ordinaryLocalFamily]

theorem derivative_ordinaryLocalFamily_low {d : ℕ} (h : ℕ) (x : Fin d → ℚ)
    {i j : ℕ} (hi : i + 1 ≤ h) :
    derivative (ordinaryLocalFamily h x (i + 1) j) =
      derivative shiftedLog * ordinaryLocalFamily h x i j := by
  have h₁ : ordinaryLocalFamily h x (i + 1) j = if j ≤ i + 1 then coeff (i + 1 - j) localExp else 0 := by
    simp only [ordinaryLocalFamily, hi, ite_true]
  have h₀ : ordinaryLocalFamily h x i j = if j ≤ i then coeff (i - j) localExp else 0 := by
    simp only [ordinaryLocalFamily, show i ≤ h by omega, ite_true]
  rw [h₁, h₀]
  rcases lt_trichotomy i j with hlt | he | hgt
  · rw [ite_eq_right (by omega : ¬j ≤ i), mul_zero]
    by_cases hj : j = i + 1
    · rw [ite_eq_left (by omega), show i + 1 - j = 0 by omega, derivative_coeff_localExp_zero]
    · rw [ite_eq_right (by omega), map_zero]
  · subst j
    rw [ite_eq_left (by omega), ite_eq_left le_rfl,
      show i + 1 - i = (i - i) + 1 by omega, derivative_coeff_localExp_succ]
  · rw [ite_eq_left (by omega), ite_eq_left hgt.le,
      show i + 1 - j = (i - j) + 1 by omega, derivative_coeff_localExp_succ]

private theorem solutionWithInitial_zero_eq_one {d : ℕ} [NeZero d] (x : Fin d → ℚ) (hx : x 0 = 1) :
    solutionWithInitial x 0 = 1 := by
  apply derivative.ext
  · simp [derivative_solutionWithInitial_zero]
  · have he := solutionWithInitial_const x (0 : Fin d)
    simpa [hx] using he

theorem derivative_ordinaryLocalFamily_first {d : ℕ} [NeZero d] (h : ℕ) (x : Fin d → ℚ)
    (hx : x 0 = 1) {j : ℕ} (hj : j ≤ h) :
    derivative (ordinaryLocalFamily h x (h + 1) j) =
      -(derivative shiftedLog * geomHalf) * ordinaryLocalFamily h x h j +
        (C (1 / 2 : ℚ) * derivative shiftedLog) * ordinaryLocalFamily h x (h + 1) j := by
  let g := solutionWithInitial x
  let β := C (1 / 2 : ℚ) * derivative shiftedLog
  let γ := -(derivative shiftedLog * geomHalf)
  have h₁ : derivative (g 1) = γ + β * g 1 := by
    have he := derivative_solutionWithInitial_one x
    rw [solutionWithInitial_zero_eq_one x hx, mul_one] at he
    dsimp [g, β, γ]
    rw [he]
    ring
  have he := coefficientDerivative_commonFamily_zero derivative shiftedLog β γ g h₁
    (derivative_solutionWithInitial_succ_succ x)
  have he' := congrArg (coeff (h - j)) he
  simp only [coeff_coefficientDerivative, map_add, coeff_C_mul] at he'
  simpa [localExp, g, β, γ, ordinaryLocalFamily, show ¬h + 1 ≤ h by omega, hj,
    show h + 1 - h - 1 = 0 by omega] using he'

theorem derivative_ordinaryLocalFamily_high {d : ℕ} (h : ℕ) (x : Fin d → ℚ)
    {i j : ℕ} (hi : h < i) :
    derivative (ordinaryLocalFamily h x (i + 1) j) =
      derivative shiftedLog * ordinaryLocalFamily h x i j +
        (C (1 / 2 : ℚ) * derivative shiftedLog) * ordinaryLocalFamily h x (i + 1) j := by
  let β := C (1 / 2 : ℚ) * derivative shiftedLog
  have he := coefficientDerivative_commonFamily_succ derivative shiftedLog β
    (solutionWithInitial x) (derivative_solutionWithInitial_succ_succ x) (i - h - 1)
  have he' := congrArg (coeff (h - j)) he
  simp only [coeff_coefficientDerivative, map_add, coeff_C_mul] at he'
  simpa [localExp, β, ordinaryLocalFamily, Nat.not_le_of_gt hi,
    show ¬i + 1 ≤ h by omega, show i + 1 - h - 1 = (i - h - 1) + 1 by omega] using he'

end EvenBeta
