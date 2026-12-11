module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

/-- The homogeneous lift of an integral coefficient vector in the
midpoint coordinate. Its total degree in the index and variable is
`2 * J + 1`. -/
noncomputable def homogeneousMultiplier (J : ℕ) (coefficients : Fin (J + 1) → ℤ)
    (n : ℕ) : Polynomial ℤ :=
  ∑ k, C (coefficients k * (-1) ^ k.val * (n : ℤ) ^ (2 * J - 2 * k.val)) *
    (X + C (2 * (n : ℤ))) ^ (2 * k.val + 1)

theorem homogeneousMultiplier_eval {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) t =
      ∑ k, (coefficients k : R) * (-1) ^ k.val * (n : R) ^ (2 * J - 2 * k.val) *
        (t + 2 * (n : R)) ^ (2 * k.val + 1) := by
  rw [homogeneousMultiplier, eval₂_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_C]
  simp

theorem homogeneousMultiplier_natDegree (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) :
    (homogeneousMultiplier J coefficients n).natDegree ≤ 2 * J + 1 := by
  unfold homogeneousMultiplier
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  have h : (X + C (2 * (n : ℤ)) : Polynomial ℤ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp only [natDegree_X, le_refl])
      (by simp only [natDegree_C, Nat.zero_le])
  have hk := k.isLt
  exact (natDegree_pow_le_of_le _ h).trans (by omega)

theorem homogeneousMultiplier_reflect {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (n : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) (-4 * (n : R) - t) =
      -(homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom R) t := by
  simp only [homogeneousMultiplier_eval, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show -4 * (n : R) - t + 2 * (n : R) = -(t + 2 * (n : R)) by ring]
  simp only [pow_succ _ (2 * k.val), pow_mul _ 2 k.val, neg_sq]
  ring

theorem homogeneousMultiplier_scale {R : Type*} [CommRing R] (J : ℕ)
    (coefficients : Fin (J + 1) → ℤ) (m p : ℕ) (t : R) :
    (homogeneousMultiplier J coefficients (m * p)).eval₂ (Int.castRingHom R) ((p : R) * t) =
      (p : R) ^ (2 * J + 1) *
        (homogeneousMultiplier J coefficients m).eval₂ (Int.castRingHom R) t := by
  simp only [homogeneousMultiplier_eval, Nat.cast_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (p : R) * t + 2 * ((m : R) * (p : R)) = (p : R) * (t + 2 * (m : R)) by ring,
    mul_pow, mul_pow]
  have hexp : (2 * J - 2 * k.val) + (2 * k.val + 1) = 2 * J + 1 := by
    have hk := k.isLt
    omega
  rw [← hexp, pow_add (p : R) (2 * J - 2 * k.val) (2 * k.val + 1)]
  ring

theorem homogeneousMultiplier_midpoint (J : ℕ) (coefficients : Fin (J + 1) → ℤ)
    (y : ℝ) :
    (homogeneousMultiplier J coefficients 1).eval₂ (Int.castRingHom ℂ) (-2 + Complex.I * y) =
      (Complex.I * y) * ∑ k, (coefficients k : ℂ) * ((y : ℂ)^2) ^ k.val := by
  rw [homogeneousMultiplier_eval, mul_sum]
  simp only [Nat.cast_one, one_pow, mul_one]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (-2 : ℂ) + Complex.I * y + 2 = Complex.I * y by ring,
    pow_succ _ (2 * k.val), pow_mul _ 2 k.val, mul_pow Complex.I _ 2, Complex.I_sq, mul_pow]
  have hsign : (-1 : ℂ) ^ k.val * (-1) ^ k.val = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : ℂ) ^ k.val * (-1) ^ k.val) *
        ((Complex.I * y) * ((coefficients k : ℂ) * ((y : ℂ)^2) ^ k.val)) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- The multiplier is bounded by a fixed constant times a power of the
variable on the grids used for the decay estimate. -/
theorem homogeneousMultiplier_growth (J : ℕ) (coefficients : Fin (J + 1) → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (y : ℝ), 1 ≤ y → (n : ℝ) ≤ y →
      |(homogeneousMultiplier J coefficients n).eval₂ (Int.castRingHom ℝ) y| ≤
        C * y ^ (2 * J + 1) := by
  let bounds (k : Fin (J + 1)) : ℝ := |(coefficients k : ℝ)| * 3 ^ (2 * k.val + 1)
  have hb (k : Fin (J + 1)) : 0 ≤ bounds k := by dsimp [bounds]; positivity
  refine ⟨1 + ∑ k, bounds k, by linarith [sum_nonneg (s := univ) (fun k _ ↦ hb k)], ?_⟩
  intro n y hy hn
  have hy₀ : 0 ≤ y := by linarith
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcenter : 0 ≤ y + 2 * (n : ℝ) := by positivity
  rw [homogeneousMultiplier_eval]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, bounds k * y ^ (2 * J + 1) := by
      refine sum_le_sum fun k _ ↦ ?_
      have hexp : (2 * J - 2 * k.val) + (2 * k.val + 1) = 2 * J + 1 := by
        have hk := k.isLt
        omega
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hn₀,
        abs_of_nonneg hcenter]
      calc
        _ ≤ |(coefficients k : ℝ)| * y ^ (2 * J - 2 * k.val) * (3 * y) ^ (2 * k.val + 1) := by
          gcongr
          linarith
        _ = bounds k * y ^ (2 * J + 1) := by
          rw [← hexp, mul_pow, pow_add]
          dsimp only [bounds]
          ring
    _ ≤ (1 + ∑ k, bounds k) * y ^ (2 * J + 1) := by
      rw [← sum_mul]
      gcongr
      linarith

end EvenBetaCounts
