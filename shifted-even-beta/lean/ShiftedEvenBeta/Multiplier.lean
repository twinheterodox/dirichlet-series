module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Basic
public import ShiftedEvenBeta.Poles

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset

/-- The homogeneous lift of an integral coefficient vector in the
midpoint coordinate. Its total degree in the index and variable is
`2 * J`. -/
noncomputable def homogeneousMultiplier (J : ℕ) (coefficients : Fin (J + 1) → ℤ)
    (n : ℕ) : Polynomial ℤ :=
  ∑ k, C (coefficients k * (-1) ^ k.val * (n : ℤ) ^ (2 * J - 2 * k.val)) *
    (X + C ((n : ℤ))) ^ (2 * k.val)

theorem homogeneousMultiplier_eval {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) t =
      ∑ k, (coefficients k : R) * (-1) ^ k.val * (n : R) ^ (2 * J - 2 * k.val) *
        (t + (n : R)) ^ (2 * k.val) := by
  rw [homogeneousMultiplier, eval₂_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_C]
  simp

theorem homogeneousMultiplier_natDegree (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) :
    (homogeneousMultiplier J coefficients n).natDegree ≤ 2 * J := by
  unfold homogeneousMultiplier
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  have h : (X + C ((n : ℤ)) : Polynomial ℤ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp only [natDegree_X, le_refl])
      (by simp only [natDegree_C, Nat.zero_le])
  have hk := k.isLt
  exact (natDegree_pow_le_of_le _ h).trans (by omega)

theorem homogeneousMultiplier_reflect {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) (-2 * (n : R) - t) =
      (homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) t := by
  simp only [homogeneousMultiplier_eval]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show -2 * (n : R) - t + (n : R) = -(t + (n : R)) by ring]
  rw [(even_two_mul k.val).neg_pow]

theorem homogeneousMultiplier_scale {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (m p : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients (m * p)).eval₂ (Int.castRingHom R) ((p : R) * t) =
      (p : R) ^ (2 * J) *
        (homogeneousMultiplier J coefficients m).eval₂ (Int.castRingHom R) t := by
  simp only [homogeneousMultiplier_eval, Nat.cast_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (p : R) * t + ((m : R) * (p : R)) = (p : R) * (t + (m : R)) by ring,
    mul_pow, mul_pow]
  have hexp : (2 * J - 2 * k.val) + (2 * k.val) = 2 * J := by
    have hk := k.isLt
    omega
  rw [show (p:R)^(2*J) = (p:R)^(2*J-2*k.val) * (p:R)^(2*k.val) by rw [← pow_add, hexp]]
  ring

end ShiftedEvenBeta
