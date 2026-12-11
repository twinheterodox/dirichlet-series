module

public import EvenBetaCounts.Contradiction
public import EvenBetaCounts.PositiveRoots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace EvenBetaCounts

/-- Solve over `ℚ` with the last weight fixed to one, then clear denominators.
The square block uses only the first `n` bases, so `n = 0` needs no exception. -/
theorem exists_cancellation_weights {n : ℕ} (x : Fin (n + 1) → ℕ) (e : Fin n → ℕ)
    (hx : Function.Injective (fun i : Fin n ↦ x i.castSucc))
    (hxpos : ∀ i : Fin n, 0 < x i.castSucc) (he : Function.Injective e) :
    ∃ w : Fin (n + 1) → ℤ, w (Fin.last n) ≠ 0 ∧
      ∀ j, ∑ i, w i * (x i : ℤ) ^ e j = 0 := by
  classical
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j ↦ (x i.castSucc : ℚ) ^ e j
  have hker (v : Fin n → ℚ) (hv : A.mulVec v = 0) : v = 0 := by
    have h (i : Fin n) : ∑ j, (x i.castSucc : ℚ) ^ e j * v j = 0 := congrFun hv i
    have h' (i : Fin n) : ∑ j, (v j : ℝ) * (x i.castSucc : ℝ) ^ e j = 0 := by
      have hi : ((∑ j, (x i.castSucc : ℚ) ^ e j * v j : ℚ) : ℝ) = 0 := by rw [h, Rat.cast_zero]
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, mul_comm] using hi
    have hxr : Function.Injective (fun i : Fin n ↦ (x i.castSucc : ℝ)) := by
      intro i j hij
      change (x i.castSucc : ℝ) = (x j.castSucc : ℝ) at hij
      exact hx (Nat.cast_injective hij)
    have hpr (i : Fin n) : 0 < (x i.castSucc : ℝ) := by exact_mod_cast hxpos i
    funext j
    have hj := generalized_vandermonde_kernel _ hxr hpr e he (fun j ↦ (v j : ℝ)) h' j
    exact Rat.cast_injective (hj.trans Rat.cast_zero.symm)
  have hA : Function.Injective A.mulVec := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hA)
  have hdt : IsUnit A.transpose.det := by simpa only [Matrix.det_transpose] using hdet
  let y (j : Fin n) : ℚ := -((x (Fin.last n) : ℚ) ^ e j)
  let v := A.transpose⁻¹.mulVec y
  have hv : A.transpose.mulVec v = y := by
    rw [show v = A.transpose⁻¹.mulVec y from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdt, Matrix.one_mulVec]
  let z : Fin (n + 1) → ℚ := Fin.lastCases 1 v
  have hq (j : Fin n) : ∑ i, z i * (x i : ℚ) ^ e j = 0 := by
    have hj : (∑ i, (x i.castSucc : ℚ) ^ e j * v i) = y j := congrFun hv j
    rw [Fin.sum_univ_castSucc]
    simp only [z, Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
    simpa only [mul_comm, y, neg_add_cancel] using
      congrArg (fun u : ℚ ↦ u + (x (Fin.last n) : ℚ) ^ e j) hj
  obtain ⟨D, hD, w, hw⟩ := exists_commonDenominator z
  refine ⟨w, ?_, ?_⟩
  · intro hzero
    have hdl := hw (Fin.last n)
    simp only [hzero, Int.cast_zero, z, Fin.lastCases_last, Rat.cast_one, mul_one] at hdl
    exact hD.ne' (by exact_mod_cast hdl.symm)
  · intro j
    have hr : ∑ i, (z i : ℝ) * (x i : ℝ) ^ e j = 0 := by exact_mod_cast hq j
    have hs : (∑ i, (w i : ℝ) * (x i : ℝ) ^ e j) = 0 := by
      simp only [hw, mul_assoc, ← Finset.mul_sum, hr, mul_zero]
    exact_mod_cast hs

end EvenBetaCounts
