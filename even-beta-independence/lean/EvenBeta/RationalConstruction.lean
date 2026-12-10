module

public import EvenBeta.MomentHeight
public import EvenBeta.QuantitativeSiegel
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! The simultaneous exact and approximate Laurent conditions in Section 2.
The integer height of each exact row comes from the expansion at 1. Rows
with small prescribed Laurent coefficients use the expansion at infinity. -/

namespace EvenBeta

open Matrix

/-- Sum of absolute entries for any row of exact equations. -/
def exactHeight (a n m : ℕ) : ℕ :=
  a * (n + 1) * (momentScale a m * (m + 1) ^ (a + 1) * 2 ^ n)

/-- Bound for the norm of one row of Laurent coefficients. The index
`ν` is the coefficient of the term of order `ν+1` at infinity. -/
def laurentHeight (a n ν : ℕ) : ℕ :=
  a * (n + 1) * ((ν + 1) ^ a * n ^ (ν + 1))

/-- The maximum coordinate size guaranteed by the counting argument. -/
noncomputable def rationalHeight {t : ℕ} (a n m : ℕ) (G : Fin t → ℕ) : ℝ :=
  (((2 * exactHeight a n m) ^ m * ∏ i, (2 * G i + 1) : ℕ) : ℝ) ^
    (((a * (n + 1) - m : ℕ) : ℝ)⁻¹)

private theorem abs_laurentEntry_le {a n ν i j : ℕ} (hn : 0 < n) (hi : i ≤ a) (hj : j ≤ n) :
    |laurentEntry ν i j| ≤ (((ν + 1) ^ a * n ^ (ν + 1) : ℕ) : ℤ) := by
  by_cases h : i ≤ ν
  · rw [laurentEntry, ite_eq_left h, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg j), abs_of_nonneg (Int.natCast_nonneg (ν.choose i))]
    exact_mod_cast Nat.mul_le_mul
      ((ν.choose_le_pow i).trans ((Nat.pow_le_pow_left (Nat.le_succ ν) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos ν) hi)))
      ((Nat.pow_le_pow_left hj _).trans (Nat.pow_le_pow_right hn (by omega : ν - i ≤ ν + 1)))
  · rw [laurentEntry, ite_eq_right h, abs_zero]
    exact Int.natCast_nonneg _

private theorem sum_abs_laurentEntry_le {a n : ℕ} (hn : 0 < n) (ν : ℕ) :
    (∑ ij : Fin a × Fin (n + 1), |laurentEntry ν ij.1 ij.2|) ≤ (laurentHeight a n ν : ℤ) := by
  unfold laurentHeight
  push_cast
  have h (ij : Fin a × Fin (n + 1)) :
      |laurentEntry ν ij.1 ij.2| ≤ (((ν + 1) ^ a * n ^ (ν + 1) : ℕ) : ℤ) :=
    abs_laurentEntry_le hn ij.1.isLt.le (Nat.le_of_lt_succ ij.2.isLt)
  calc
    _ ≤ ∑ _ : Fin a × Fin (n + 1), (((ν + 1) ^ a * n ^ (ν + 1) : ℕ) : ℤ) :=
      Finset.sum_le_sum fun ij _ ↦ h ij
    _ = _ := by simp

private theorem sum_abs_momentEntry_le (a n m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (∑ ij : Fin a × Fin (n + 1), |momentEntry a m k ij.1 ij.2|) ≤ (exactHeight a n m : ℤ) := by
  unfold exactHeight
  push_cast
  calc
    _ ≤ ∑ _ : Fin a × Fin (n + 1),
      ((momentScale a m * (m + 1) ^ (a + 1) * 2 ^ n : ℕ) : ℤ) :=
      Finset.sum_le_sum fun ij _ ↦ abs_momentEntry_le ij.1.isLt.le hk (Nat.le_of_lt_succ ij.2.isLt)
    _ = _ := by simp

private theorem scaled_coeff_logarithmicMoments {a n m k : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (hk : k ≤ m) :
    (momentScale a m : ℚ) * PowerSeries.coeff k (logarithmicMoments c) =
      ((∑ ij, momentEntry a m k ij.1 ij.2 * c ij : ℤ) : ℚ) := by
  simp only [logarithmicMoments, map_sum, PowerSeries.coeff_C_mul, Int.cast_sum,
    Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [cast_momentEntry ij.1.isLt.le hk]
  ring

private theorem abs_laurentCoeff_le {a n : ℕ} (hn : 0 < n)
    (c : Fin a × Fin (n + 1) → ℤ)
    {X : ℝ} (h₀ : 0 ≤ X) (hX : ∀ ij, |(c ij : ℝ)| ≤ X) (ν : ℕ) :
    |(laurentCoeff c ν : ℝ)| ≤ X * (laurentHeight a n ν : ℝ) := by
  let f (ij : Fin a × Fin (n + 1)) : ℝ := (laurentEntry ν ij.1 ij.2 : ℝ)
  let g (ij : Fin a × Fin (n + 1)) : ℝ := (c ij : ℝ)
  have hsum : (∑ ij, |f ij|) ≤ (laurentHeight a n ν : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_abs, Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).2 (sum_abs_laurentEntry_le (a := a) hn ν)
  have hc : (laurentCoeff c ν : ℝ) = ∑ ij, f ij * g ij := by
    simp only [laurentCoeff, Int.cast_sum, Int.cast_mul, f, g]
  rw [hc]
  calc
    _ ≤ ∑ ij, |f ij * g ij| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij, |f ij| * X := by
      apply Finset.sum_le_sum
      intro ij _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hX ij) (abs_nonneg _)
    _ = (∑ ij, |f ij|) * X := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by rw [mul_comm X]; exact mul_le_mul_of_nonneg_right hsum h₀

/-- Simultaneous exact vanishing, prescribed shrinkage of the next
coefficients, and a uniform bound for the full Laurent expansion. -/
theorem exists_quantitative_laurent {a n m t : ℕ} (hn : 0 < n) (hm : m < a * (n + 1))
    (G : Fin t → ℕ) :
    ∃ c : Fin a × Fin (n + 1) → ℤ, c ≠ 0 ∧
      (∀ ij, (|c ij| : ℝ) ≤ rationalHeight a n m G) ∧
      (∀ ν < m, laurentCoeff c ν = 0) ∧
      (∀ q : Fin t, (|laurentCoeff c (m + q)| : ℝ) * (G q : ℝ) <
        rationalHeight a n m G * laurentHeight a n (m + q)) ∧
      (∀ ν, (|laurentCoeff c ν| : ℝ) ≤ rationalHeight a n m G * laurentHeight a n ν) := by
  let A : Matrix (Fin m) (Fin a × Fin (n + 1)) ℤ :=
    fun k ij ↦ momentEntry a m k ij.1 ij.2
  let C : Matrix (Fin t) (Fin a × Fin (n + 1)) ℤ :=
    fun q ij ↦ laurentEntry (m + q) ij.1 ij.2
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm
  have hH : 0 < exactHeight a n m := by
    unfold exactHeight
    exact Nat.mul_pos (Nat.mul_pos ha (Nat.succ_pos n))
      (Nat.mul_pos (Nat.mul_pos (momentScale_pos a m) (pow_pos (Nat.succ_pos m) _))
        (pow_pos (by decide) _))
  have hJ (ν : ℕ) : 0 < laurentHeight a n ν := by
    unfold laurentHeight
    positivity
  obtain ⟨c, hc, hcX, hcA, hcC⟩ := exists_integer_forms_of_row_bounds A C
    (fun _ ↦ exactHeight a n m) (fun q ↦ laurentHeight a n (m + q)) G
    (by simpa using hm) (fun _ ↦ hH) (fun q ↦ hJ (m + q))
    (fun k ↦ sum_abs_momentEntry_le a n m k.isLt.le)
    (fun q ↦ sum_abs_laurentEntry_le hn (m + q))
  have hsize : (((∏ _ : Fin m, (2 * exactHeight a n m : ℕ)) *
      (∏ i, (2 * G i + 1 : ℕ)) : ℕ) : ℝ) ^
      (((Fintype.card (Fin a × Fin (n + 1)) - Fintype.card (Fin m) : ℕ) : ℝ)⁻¹) =
        rationalHeight a n m G := by simp [rationalHeight]
  rw [hsize] at hcX hcC
  have h₀ : 0 ≤ rationalHeight a n m G := by unfold rationalHeight; positivity
  refine ⟨c, hc, hcX, laurent_vanishing_of_moments c ?_, ?_, abs_laurentCoeff_le hn c h₀ hcX⟩
  · intro k hk
    have he : (∑ ij, momentEntry a m k ij.1 ij.2 * c ij : ℤ) = 0 :=
      congrFun hcA (⟨k, hk⟩ : Fin m)
    have hV := scaled_coeff_logarithmicMoments c hk.le
    rw [he, Int.cast_zero, mul_eq_zero] at hV
    exact hV.resolve_left (by exact_mod_cast (momentScale_pos a m).ne')
  · simpa only [C, Matrix.mulVec, dotProduct, laurentCoeff] using hcC

end EvenBeta
