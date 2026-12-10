module

public import EvenBeta.OrdinaryRemainders
public import EvenBeta.LiftedOrderCount

@[expose] public section

/-! Combine the local remainders into the weak-rank result for a
partial-fraction array with nonzero highest pole polynomial. -/

namespace EvenBeta

open scoped Polynomial

theorem weak_rank_of_order_count {b n h M k m : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (hb : 0 < b) (hM : 0 < M) (hn : n ≤ M)
    (hc : polePolynomial c ⟨b - 1, by omega⟩ ≠ 0)
    (hz : ∀ l < m, laurentCoeff c l = 0)
    (hcount : 4 * M * (h + 1) + 2 * b * n + (h + b + 1) * (2 * (h + b)) <
      2 * (h + 1) * (k - (h + b)) + 2 * m)
    (x : Fin (b + h + 1) → ℚ)
    (hker : ∀ p ≤ h, ∀ l, 2 * M + 1 ≤ l → l < k →
      ∑ j : Fin (b + h + 1), rationalRow (h := h) c M p j l * x j = 0) :
    x 0 = 0 := by
  by_contra hx
  let y (j : Fin (b + h + 1)) := x j / x 0
  have hy : y 0 = 1 := div_self hx
  have hyker (p : ℕ) (hp : p ≤ h) (l : ℕ) (hl : 2 * M + 1 ≤ l) (hk : l < k) :
      PowerSeries.coeff l (formalRowValue c M p y) = 0 := by
    rw [coeff_formalRowValue c M p l y]
    simp only [y, ← mul_div_assoc, ← Finset.sum_div]
    rw [hker p hp l hl hk, zero_div]
  let T (p : ℕ) : ℚ[X] := rankCorrection c M p y
  let S := liftedCommonRow c h M T
  have hp (t : ℂ) (ht : t ^ 2 = -1) :
      (Polynomial.X - Polynomial.C t) ^ ((h + 1) * (k - (h + b))) ∣ liftedDeterminant h S := by
    apply pow_X_sub_C_dvd_liftedDeterminant_ordinary
      S t (fun i j ↦ liftedOrdinaryColumn h y t ht i.val j)
    · exact fun j hj ↦ localChainSolution_liftedOrdinaryColumn h y hy t ht hj
    · intro i j hi _
      rw [constantCoeff_liftedOrdinaryColumn h y t ht hi]
      simp only [Fin.ext_iff]
    · exact fun j hj ↦ pow_X_dvd_liftedOrdinary_remainder hM c y hyker t ht hj
  have hd := lifted_order_count hM hn S
    (liftedCommonRow_last_ne_zero c h M T hb hc)
    (natDegree_liftedCommonRow_le c h M hM T (fun p _ ↦ natDegree_rankCorrection_le c M p y))
    (X_pow_dvd_liftedCommonRow c h M T)
    (pow_X_sub_C_dvd_liftedCommonRow_det c h M T hb 1 (by norm_num) hz)
    (pow_X_sub_C_dvd_liftedCommonRow_det c h M T hb (-1) (by norm_num) hz)
    (hp Complex.I Complex.I_sq)
    (hp (-Complex.I) (by rw [neg_sq, Complex.I_sq]))
  exact hcount.not_ge hd

end EvenBeta
