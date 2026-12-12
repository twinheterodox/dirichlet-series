module

public import ShiftedEvenBeta.Gram
public import ShiftedEvenBeta.Lift

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

variable {k m a : ℕ}

theorem combination_degree (m : ℕ) (v : Fin (k+1) → ℚ) :
    (combination m v).natDegree ≤ weightDegree (k+1) m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [smul_eq_C_mul]
  exact (natDegree_C_mul_le _ _).trans (kernel_degree ..)

theorem combination_expands (D : ℕ) (v : Fin (k+1) → ℚ)
    (c : Fin (k+1) → Pole 1 → Fin a → ℚ)
    (hc : ∀ i, IsPoleExpansion (k+1) m a 1 (rowPoly m i) (c i)) :
    IsPoleExpansion (k+1) m a 1 (C (D : ℚ) * combination m v)
      (fun h j ↦ ∑ i, (D : ℚ) * v i * c i h j) := by
  unfold IsPoleExpansion Expands at *
  have he : weightedNumerator (k+1) m a 1 (C (D : ℚ) * combination m v) =
      ∑ i, C ((D : ℚ) * v i) * weightedNumerator (k+1) m a 1 (rowPoly m i) := by
    simp only [weightedNumerator, combination, smul_eq_C_mul, mul_sum, sum_mul, map_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  simp only [hc, mul_sum, smul_eq_C_mul, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem combination_row (D : ℕ) (v : Fin (k+1) → ℚ)
    (c : Fin (k+1) → Pole 1 → Fin a → ℚ) (i : Fin (k+1)) (m : ℕ) :
    rowConstant m (oddBase i) (fun h j ↦ ∑ l, (D : ℚ) * v l * c l h j) =
      (D : ℚ) * (gramRows m c).mulVec v i := by
  simp only [Matrix.mulVec, dotProduct, gramRows, row_at_one, derived,
    div_eq_mul_inv, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- First solve the finite rational matrix problem. Clearing the Taylor
coefficients only scales the resulting row constants by a positive integer. -/
theorem seedConstruction : SeedConstruction := by
  intro m k a hm _ hdeg
  have hex (i : Fin (k+1)) : ∃ c, IsPoleExpansion (k+1) m a 1 (rowPoly m i) c :=
    exists_poleExpansion hdeg _ (kernel_degree ..)
  choose c hc using hex
  obtain ⟨u, hu, hn⟩ := exists_integer_gram_seed (gramRows m c) (gram_nondegenerate hm hdeg c hc)
  let v : Fin (k+1) → ℚ := fun i ↦ u i
  obtain ⟨D, hD, z, hz⟩ := lift_symmetric (mirror_combination m v) (combination_degree m v)
  refine ⟨weightDegree (k+1) m / 2, by omega, z, fun d hd ↦ ?_⟩
  rw [hz] at hd
  rw [poleExpansion_unique hd (combination_expands D v c hc)]
  constructor
  · intro i
    rw [combination_row]
    exact mul_eq_zero_of_right _ (hu i)
  · rw [combination_row]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hn

end
end ShiftedEvenBeta
