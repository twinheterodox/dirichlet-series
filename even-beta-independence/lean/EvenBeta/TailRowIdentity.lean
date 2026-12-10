module

public import EvenBeta.TailContinuation
public import EvenBeta.DerivativeRowSum
import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-! The two continued sums differ by the reflected row and an explicit
polynomial of degree at most `2M-1`. -/

namespace EvenBeta

open scoped Polynomial Topology

noncomputable def tailCorrectionPolynomial {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) : ℝ[X] :=
  ∑ ij : Fin a × Fin (n + 1),
    Polynomial.C (poleWeight c p ij) *
      (tailCorrection M ij.2.val (ij.1.val + p + 1)).map (Rat.castHom ℝ)

private theorem natDegree_tailCorrectionPolynomial_le {a n M : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (hn : n ≤ M) (p : ℕ) :
    (tailCorrectionPolynomial c M p).natDegree ≤ 2 * M - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro ij _
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_map_le.trans (natDegree_tailCorrection_le
      ((Nat.le_of_lt_succ ij.2.isLt).trans hn) _))

private theorem eval_tailCorrection (M j s : ℕ) (z : ℝ) :
    ((tailCorrection M j s).map (Rat.castHom ℝ)).eval z =
      -(∑ l ∈ Finset.range (M + j), z ^ (M + j - l - 1) / halfExponent s l) +
        (-1 : ℝ) ^ s * ∑ l ∈ Finset.range (M - j), z ^ (M + j + l) / halfExponent s l := by
  rw [Polynomial.eval_map]
  simp only [tailCorrection, Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_monomial]
  push_cast [halfExponent]
  simp only [div_eq_mul_inv, map_neg, map_one, map_pow, map_inv₀, map_add, map_mul, map_natCast, map_ofNat]
  simp_rw [mul_comm]

private theorem tail_term_identity {M j s : ℕ} {z : ℝ} (hz : z ≠ 0) :
    z ^ (M + j) * z⁻¹ * halfPhiTail s (M + j) z⁻¹ -
      (-1 : ℝ) ^ s * z ^ (M + j) * halfPhiTail s (M - j) z =
    z ^ (M + j) * reflectedPhi s z + ((tailCorrection M j s).map (Rat.castHom ℝ)).eval z := by
  rw [eval_tailCorrection]
  unfold halfPhiTail reflectedPhi
  have hpos :
      z ^ (M + j) * z⁻¹ * (∑ l ∈ Finset.range (M + j), z⁻¹ ^ l / halfExponent s l) =
        ∑ l ∈ Finset.range (M + j), z ^ (M + j - l - 1) / halfExponent s l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have h₀ : l + 1 ≤ M + j := Finset.mem_range.mp hl
    have he : M + j = (M + j - l - 1) + (l + 1) := by omega
    calc
      _ = (z ^ (M + j) * (z⁻¹ * z⁻¹ ^ l)) / halfExponent s l := by ring
      _ = _ := by
        rw [← pow_succ', inv_pow, he, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
        congr 2
        omega
  have hneg :
      z ^ (M + j) * (∑ l ∈ Finset.range (M - j), z ^ l / halfExponent s l) =
        ∑ l ∈ Finset.range (M - j), z ^ (M + j + l) / halfExponent s l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [pow_add]
    ring
  linear_combination -(hpos) + ((-1 : ℝ) ^ s) * hneg

private theorem reflectedRowValue_eq_weighted_poles {a n h : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (M : ℕ) {p : ℕ} (hp : p ≤ h) (z : ℝ) :
    reflectedRowValue (h := h) c M p z =
      ∑ ij : Fin a × Fin (n + 1), poleWeight c p ij *
        (z ^ (M + ij.2.val) * reflectedPhi (ij.1.val + p + 1) z) := by
  let f : ℤ[X] →+* ℝ := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
  have hf (P : ℤ[X]) : f P = (P.map (Int.castRingHom ℝ)).eval z := rfl
  unfold reflectedRowValue
  simp only [← hf]
  rw [sum_derivativeRow_eq_pole_sum f c M hp (fun i ↦ reflectedSolution i z),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, polePolynomial, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.map_monomial, Polynomial.eval_monomial]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  simp only [reflectedSolution, poleWeight]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [show (Int.castRingHom ℝ) (c (i, j)) = (c (i, j) : ℝ) from rfl]
  ring

theorem tailRowIdentity {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M : ℕ)
    {p : ℕ} (hp : p ≤ h) {z : ℝ} (hz : z ≠ 0) :
    positiveTail c M p z - negativeTail c M p z =
      reflectedRowValue (h := h) c M p z + (tailCorrectionPolynomial c M p).eval z := by
  rw [reflectedRowValue_eq_weighted_poles c M hp]
  unfold positiveTail negativeTail tailCorrectionPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← mul_sub, ← mul_add, tail_term_identity hz]

/-- Once the polynomial correction is killed, only the two continued
tails contribute to the normalized derivatives. -/
theorem coeff_analyticTaylor_tailRowValue {a n h M : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (hn : n ≤ M) {p k : ℕ} (hp : p ≤ h)
    (hk : 2 * M - 1 < k) :
    PowerSeries.coeff k (analyticTaylor (-1) (reflectedRowValue (h := h) c M p)) =
      PowerSeries.coeff k (analyticTaylor (-1) (positiveTail c M p)) -
      PowerSeries.coeff k (analyticTaylor (-1) (negativeTail c M p)) := by
  have hp' := analyticAt_positiveTail c M p (by norm_num : (-1 : ℝ) < 0)
  have hn' := analyticAt_negativeTail c M p (by norm_num : (-1 : ℝ) < 0)
  have hV : AnalyticAt ℝ (fun z ↦ (tailCorrectionPolynomial c M p).eval z) (-1) :=
    (AnalyticOnNhd.eval_polynomial _ ) (-1) (Set.mem_univ _)
  have he : (fun z ↦ reflectedRowValue (h := h) c M p z) =ᶠ[nhds (-1)]
      (fun z ↦ (positiveTail c M p z - negativeTail c M p z) -
        (tailCorrectionPolynomial c M p).eval z) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with z hz
    rw [tailRowIdentity c M hp hz.ne, add_sub_cancel_right]
  rw [analyticTaylor_congr he,
    analyticTaylor_sub (f := fun z ↦ positiveTail c M p z - negativeTail c M p z) (hp'.sub hn') hV,
    analyticTaylor_sub hp' hn', analyticTaylor_polynomial, map_sub, map_sub, seriesAt_apply,
    Polynomial.coeff_coe]
  have hdeg := (natDegree_tailCorrectionPolynomial_le c hn p).trans_lt hk
  have hdeg' : (Polynomial.taylor (-1) (tailCorrectionPolynomial c M p)).natDegree < k := by
    rw [Polynomial.taylor_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact hdeg
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg', sub_zero]

end EvenBeta
