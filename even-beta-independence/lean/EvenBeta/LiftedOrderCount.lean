module

public import EvenBeta.LiftedRank
import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! Counting the determinant's orders at the two ordinary points and
the three roots of the multiplier. -/

namespace EvenBeta

open Polynomial Matrix
open scoped Polynomial

private theorem sum_column_split (h b x y : ℕ) :
    (∑ i : Fin (h + b + 1), if i.val ≤ h then x else y) = (h + 1) * x + b * y := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ h then x else y),
    show h + b + 1 = h + 1 + b by omega, Finset.sum_range_add]
  have hx : ∀ i ∈ Finset.range (h + 1), (if i ≤ h then x else y) = x := by
    intro i hi
    rw [ite_eq_left (by have := Finset.mem_range.mp hi; omega)]
  have hy : ∀ i ∈ Finset.range b, (if h + 1 + i ≤ h then x else y) = y := by
    intro i _
    rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hx, Finset.sum_congr rfl hy]
  simp

/-- At an ordinary point, the first `h+1` columns give the stated
orders. Their initial values in these rows form the identity, so the
remaining standard columns complete the local change of basis. -/
theorem pow_X_sub_C_dvd_liftedDeterminant_ordinary {h b k : ℕ}
    (s : Fin (h + b + 1) → ℂ[X]) (t : ℂ)
    (y : Fin (h + b + 1) → Fin (h + b + 1) → PowerSeries ℂ)
    (hc : ∀ j, j.val ≤ h → LocalChainSolution (seriesAt t liftedMultiplier)
      (fun i ↦ seriesAt t (liftedLinks h i)) (fun i ↦ y i j))
    (hy : ∀ i j, i.val ≤ h → j.val ≤ h →
      PowerSeries.constantCoeff (y i j) = if i = j then 1 else 0)
    (hr : ∀ j, j.val ≤ h → PowerSeries.X ^ k ∣ ∑ i, seriesAt t (s i) * y i j) :
    (X - C t) ^ ((h + 1) * (k - (h + b))) ∣ liftedDeterminant h s := by
  classical
  let Y : Matrix (Fin (h + b + 1)) (Fin (h + b + 1)) (PowerSeries ℂ) :=
    fun i j ↦ if j.val ≤ h then y i j else (1 : Matrix _ _ (PowerSeries ℂ)) i j
  let Z := (PowerSeries.constantCoeff (R := ℂ)).mapMatrix Y
  have hz : Z.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hneq : i ≠ j := ne_of_lt hij
    by_cases hj : j.val ≤ h
    · have hi : i.val ≤ h := Nat.le_trans (Nat.le_of_lt hij) hj
      change PowerSeries.constantCoeff (Y i j) = _
      simpa [Y, hj, hneq] using hy i j hi hj
    · change PowerSeries.constantCoeff (Y i j) = _
      simp [Y, hj, Matrix.one_apply, hneq]
  have hd (i : Fin (h + b + 1)) : Z i i = 1 := by
    by_cases hi : i.val ≤ h
    · change PowerSeries.constantCoeff (Y i i) = _
      simpa [Y, hi] using hy i i hi hi
    · change PowerSeries.constantCoeff (Y i i) = _
      simp [Y, hi]
  have hY : IsUnit Y.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    change IsUnit Z.det
    rw [Matrix.det_of_isLowerTriangular _ hz]
    simp [hd]
  let e (j : Fin (h + b + 1)) := if j.val ≤ h then k else 0
  have he : (∑ j, (e j - (h + b))) = (h + 1) * (k - (h + b)) := by
    simpa only [e, apply_ite (fun q : ℕ ↦ q - (h + b)), Nat.zero_sub, mul_zero, add_zero]
      using sum_column_split h b (k - (h + b)) 0
  rw [← he]
  apply pow_X_sub_C_dvd_det_of_chain_remainders _ _ _ _ Y hY e
  · intro j hj
    have hj' : j.val ≤ h := by
      by_contra hh
      exact hj (ite_eq_right hh)
    have hd' : Y.col j = fun i ↦ y i j := by
      funext i
      change Y i j = _
      simp [Y, hj']
    rw [hd']
    exact hc j hj'
  · intro j
    by_cases hj : j.val ≤ h
    · simpa [e, Y, hj] using hr j hj
    · simp [e, hj]

private def rankPoints : Fin 5 → ℂ := ![0, 1, -1, Complex.I, -Complex.I]

private theorem injective_rankPoints : Function.Injective rankPoints := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [rankPoints, Complex.ext_iff] at h
  all_goals rfl

/-- The degree of the determinant, less the forced order at zero,
bounds the combined orders at the other four points. -/
theorem lifted_order_count {h b M n k m : ℕ} (hM : 1 ≤ M) (hn : n ≤ M)
    (s : Fin (h + b + 1) → ℂ[X])
    (hs : s (Fin.last (h + b)) ≠ 0)
    (hdeg : ∀ j, (s j).natDegree ≤ if j.val ≤ h then 4 * M else 2 * (M + n) - 1)
    (hzero : ∀ j, X ^ (if j.val ≤ h then 0 else 2 * M - 1) ∣ s j)
    (h₁ : (X - C (1 : ℂ)) ^ m ∣ liftedDeterminant h s)
    (h₂ : (X - C (-1 : ℂ)) ^ m ∣ liftedDeterminant h s)
    (h₃ : (X - C Complex.I) ^ ((h + 1) * (k - (h + b))) ∣ liftedDeterminant h s)
    (h₄ : (X - C (-Complex.I)) ^ ((h + 1) * (k - (h + b))) ∣ liftedDeterminant h s) :
    2 * (h + 1) * (k - (h + b)) + 2 * m ≤
      4 * M * (h + 1) + 2 * b * n + (h + b + 1) * (2 * (h + b)) := by
  let cap (j : Fin (h + b + 1)) := if j.val ≤ h then 4 * M else 2 * (M + n) - 1
  have hcap : Antitone cap := by
    intro j l hjl
    have hjl' : j.val ≤ l.val := hjl
    by_cases hl : l.val ≤ h
    · simp [cap, hl, hjl'.trans hl]
    · by_cases hj : j.val ≤ h
      · simp [cap, hl, hj]
        omega
      · simp [cap, hl, hj]
  have hdeg' := natDegree_liftedDeterminant_le h hcap hdeg
  simp only [cap, Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul, sum_column_split] at hdeg'
  change (liftedDeterminant h s).natDegree ≤ (h + 1) * (4 * M) +
    b * (2 * (M + n) - 1) + (h + b + 1) * (2 * (h + b)) at hdeg'
  have hz := X_pow_dvd_liftedDeterminant h (e := fun j ↦ if j.val ≤ h then 0 else 2 * M - 1)
    (by
      intro j l hjl
      have hjl' : j.val ≤ l.val := hjl
      by_cases hl : l.val ≤ h
      · simp [hl, hjl'.trans hl]
      · by_cases hj : j.val ≤ h <;> simp [hj, hl]) hzero
  rw [sum_column_split, mul_zero, zero_add] at hz
  let e : Fin 5 → ℕ := ![b * (2 * M - 1), m, m, (h + 1) * (k - (h + b)), (h + 1) * (k - (h + b))]
  have hdiv : ∀ i, (X - C (rankPoints i)) ^ e i ∣ liftedDeterminant h s := by
    intro i
    fin_cases i
    · simpa [rankPoints, e] using hz
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hsum := sum_root_orders_le_natDegree rankPoints injective_rankPoints e
    (liftedDeterminant_ne_zero h s hs) hdiv
  simp [e, Fin.sum_univ_succ] at hsum
  have hsplit : 2 * (M + n) - 1 = (2 * M - 1) + 2 * n := by omega
  rw [hsplit, Nat.mul_add] at hdeg'
  have hh : 4 * M * (h + 1) = (h + 1) * (4 * M) := by ring
  have hb : 2 * b * n = b * (2 * n) := by ring
  have hk : 2 * (h + 1) * (k - (h + b)) = 2 * ((h + 1) * (k - (h + b))) := by ring
  rw [hh, hb, hk]
  omega

end EvenBeta
