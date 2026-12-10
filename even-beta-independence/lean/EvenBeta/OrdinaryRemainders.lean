module

public import EvenBeta.DerivativeRowSum
public import EvenBeta.LiftedCommonRow
public import EvenBeta.LiftedOrdinary

@[expose] public section

/-! A kernel vector for the derivative rows gives the correction
polynomials and high-order zeros of all the ordinary local remainders. -/

namespace EvenBeta

open PowerSeries
open scoped Polynomial

/-- The degree-`2M` Taylor correction, divided by the factorial of
the partial-fraction derivative order. -/
noncomputable def rankCorrection {b n h : ℕ} (c : Fin b × Fin (n + 1) → ℤ) (M p : ℕ)
    (x : Fin (b + h + 1) → ℚ) : ℚ[X] :=
  Polynomial.C (-(p.factorial : ℚ)⁻¹) *
    Polynomial.taylor 1 (trunc (2 * M + 1) (formalRowValue c M p x))

theorem natDegree_rankCorrection_le {b n h : ℕ} (c : Fin b × Fin (n + 1) → ℤ) (M p : ℕ)
    (x : Fin (b + h + 1) → ℚ) : (rankCorrection c M p x).natDegree ≤ 2 * M := by
  unfold rankCorrection
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_taylor]
  exact Nat.le_of_lt_succ (natDegree_trunc_lt _ _)

theorem seriesAt_rankCorrection {b n h : ℕ} (c : Fin b × Fin (n + 1) → ℤ) (M p : ℕ)
    (x : Fin (b + h + 1) → ℚ) :
    seriesAt (-1 : ℚ) (rankCorrection c M p x) =
      C (-(p.factorial : ℚ)⁻¹) * (trunc (2 * M + 1) (formalRowValue c M p x) : PowerSeries ℚ) := by
  rw [rankCorrection, map_mul, seriesAt_C, seriesAt_apply, Polynomial.taylor_taylor,
    neg_add_cancel, Polynomial.taylor_zero]

private noncomputable def auxiliaryRemainders {b n h : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (M : ℕ) (x : Fin (b + h + 1) → ℚ) : PowerSeries (PowerSeries ℚ) :=
  mk (fun p ↦ seriesAt (-1 : ℚ) (rankCorrection c M p x)) +
    ∑ i : Fin b, C (((X : PowerSeries ℚ) - 1) ^ M *
      seriesAt (-1 : ℚ) ((polePolynomial c i).map (Int.castRingHom ℚ))) *
      shiftedFamily (solutionWithInitial x) i.val

private theorem coeff_auxiliaryRemainders {b n h : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (M : ℕ) {p : ℕ} (hp : p ≤ h) (x : Fin (b + h + 1) → ℚ) :
    coeff p (auxiliaryRemainders c M x) =
      C ((p.factorial : ℚ)⁻¹) *
        (formalRowValue c M p x - (trunc (2 * M + 1) (formalRowValue c M p x) : PowerSeries ℚ)) := by
  simp only [auxiliaryRemainders, map_add, map_sum, coeff_mk, coeff_C_mul, coeff_shiftedFamily]
  rw [seriesAt_rankCorrection, mul_sub, formalRowValue_eq_pole_sum c M hp, Finset.mul_sum,
    show C (-(p.factorial : ℚ)⁻¹) = -C ((p.factorial : ℚ)⁻¹) by rw [map_neg],
    neg_mul]
  simp only [sub_eq_add_neg, one_mul]
  rw [add_comm (-(C ((p.factorial : ℚ)⁻¹) * _))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, map_mul, map_mul, map_pow,
    map_neg, map_one]
  have he : C ((p.factorial : ℚ)⁻¹) * C (p.factorial : ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  rw [← map_natCast (C : ℚ →+* PowerSeries ℚ)]
  linear_combination -(((-1 : PowerSeries ℚ) ^ p * C (((i.val + p).choose p : ℕ) : ℚ) *
    (X + -1) ^ M * seriesAt (-1 : ℚ) ((polePolynomial c i).map (Int.castRingHom ℚ))) *
      solutionWithInitial x (i.val + p + 1)) * he

private theorem X_pow_dvd_coeff_auxiliaryRemainders {b n h M k : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (x : Fin (b + h + 1) → ℚ)
    (hker : ∀ p ≤ h, ∀ l, 2 * M + 1 ≤ l → l < k → coeff l (formalRowValue c M p x) = 0)
    {p : ℕ} (hp : p ≤ h) : X ^ k ∣ coeff p (auxiliaryRemainders c M x) := by
  rw [coeff_auxiliaryRemainders c M hp x]
  apply dvd_mul_of_dvd_right
  rw [X_pow_dvd_iff]
  intro l hl
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc]
  by_cases h : l < 2 * M + 1
  · simp [h]
  · rw [ite_eq_right h, sub_zero]
    exact hker p hp l (by omega) hl

private theorem X_pow_dvd_coeff_localExp_mul_auxiliaryRemainders {b n h M k : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (x : Fin (b + h + 1) → ℚ)
    (hker : ∀ p ≤ h, ∀ l, 2 * M + 1 ≤ l → l < k → coeff l (formalRowValue c M p x) = 0)
    {q : ℕ} (hq : q ≤ h) : X ^ k ∣ coeff q (localExp * auxiliaryRemainders c M x) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.dvd_sum
  intro p _
  exact dvd_mul_of_dvd_right (X_pow_dvd_coeff_auxiliaryRemainders c x hker (by omega)) _

private theorem sum_low_family (T : ℕ → ℚ[X]) {h j : ℕ} (hj : j ≤ h) :
    (∑ i : Fin (h + 1), seriesAt (-1 : ℚ) (T (h - i.val)) *
      (if j ≤ i.val then coeff (i.val - j) localExp else 0)) =
    coeff (h - j) (localExp * mk (fun p ↦ seriesAt (-1 : ℚ) (T p))) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ seriesAt (-1 : ℚ) (T (h - i)) *
      (if j ≤ i then coeff (i - j) localExp else 0)),
    ← Finset.sum_range_reflect, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [← Finset.sum_range_reflect]
  have he : ∀ p ∈ Finset.range (h + 1),
      seriesAt (-1 : ℚ) (T (h - (h + 1 - 1 - p))) *
        (if j ≤ h + 1 - 1 - p then coeff (h + 1 - 1 - p - j) localExp else 0) =
      if p < h - j + 1 then seriesAt (-1 : ℚ) (T p) * coeff (h - j - p) localExp else 0 := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    have hs : h - (h + 1 - 1 - p) = p := by omega
    by_cases hq : p < h - j + 1
    · rw [ite_eq_left hq, ite_eq_left (by omega), hs,
        show h + 1 - 1 - p - j = h - j - p by omega]
    · rw [ite_eq_right hq, ite_eq_right (by omega), mul_zero]
  rw [Finset.sum_congr rfl he]
  let f (p : ℕ) := seriesAt (-1 : ℚ) (T p) * coeff (h - j - p) localExp
  have he' : (∑ p ∈ Finset.range (h + 1), if p < h - j + 1 then f p else 0) =
      ∑ p ∈ Finset.range (h - j + 1), f p := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he']
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  simp only [f, Nat.succ_eq_add_one, coeff_mk]
  rw [show h - j + 1 - 1 - p = h - j - p by omega,
    show h - j - (h - j - p) = p by omega, mul_comm]


private theorem ordinarySubstitution_seriesAt (t : ℂ) (ht : t ^ 2 = -1) (P : ℚ[X]) :
    ordinarySubstitution t ht (seriesAt (-1 : ℚ) P) =
      seriesAt t ((P.map (Rat.castHom ℂ)).comp (Polynomial.X ^ 2)) := by
  change substituteSquare t (-1) ht (map (Rat.castHom ℂ) (seriesAt (-1 : ℚ) P)) = _
  have he : map (Rat.castHom ℂ) (seriesAt (-1 : ℚ) P) =
      seriesAt (-1 : ℂ) (P.map (Rat.castHom ℂ)) := by
    rw [seriesAt_apply, ← Polynomial.polynomial_map_coe, Polynomial.map_taylor, map_neg, map_one,
      seriesAt_apply]
  rw [he, substituteSquare_seriesAt]

private theorem map_int_rat_complex (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) = P.map (Int.castRingHom ℂ) := by
  rw [Polynomial.map_map]
  congr 1

private theorem liftedOrdinary_remainder {b n h M : ℕ} (hM : 0 < M)
    (c : Fin b × Fin (n + 1) → ℤ) (x : Fin (b + h + 1) → ℚ) (t : ℂ) (ht : t ^ 2 = -1)
    {j : ℕ} (hj : j ≤ h) :
    (∑ i : Fin (h + b + 1),
      seriesAt t (liftedCommonRow c h M (fun p ↦ rankCorrection c M p x) i) *
        liftedOrdinaryColumn h x t ht i.val j) =
      ordinarySubstitution t ht (coeff (h - j) (localExp * auxiliaryRemainders c M x)) := by
  rw [sum_lifted_columns h b]
  have hlow (i : Fin (h + 1)) : i.val ≤ h := Nat.le_of_lt_succ i.isLt
  have hhigh (i : Fin b) : ¬h + 1 + i.val ≤ h := by omega
  have he₀ : (∑ i : Fin (h + 1),
      seriesAt t (liftedCommonRow c h M (fun p ↦ rankCorrection c M p x) ⟨i.val, by
        have := i.isLt; omega⟩) * liftedOrdinaryColumn h x t ht i.val j) =
      ordinarySubstitution t ht (coeff (h - j) (localExp *
        mk (fun p ↦ seriesAt (-1 : ℚ) (rankCorrection c M p x)))) := by
    rw [← sum_low_family _ hj, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [liftedCommonRow, liftedOrdinaryColumn, ordinaryLocalFamily, hlow,
      dite_true, ite_true, one_mul, map_mul, ordinarySubstitution_seriesAt]
  have hsum : coeff (h - j) (localExp * auxiliaryRemainders c M x) =
      coeff (h - j) (localExp * mk (fun p ↦ seriesAt (-1 : ℚ) (rankCorrection c M p x))) +
      ∑ i : Fin b, ((X : PowerSeries ℚ) - 1) ^ M *
          seriesAt (-1 : ℚ) ((polePolynomial c i).map (Int.castRingHom ℚ)) *
          coeff (h - j) (localExp * shiftedFamily (solutionWithInitial x) i.val) := by
    simp only [auxiliaryRemainders, mul_add, Finset.mul_sum, map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_left_comm, coeff_C_mul]
  rw [he₀, hsum, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : (h + 1 + i.val) - h - 1 = i.val := by omega
  simp only [liftedCommonRow, hhigh, dite_false, hi, liftedOrdinaryColumn, ite_false,
    ordinaryLocalFamily, map_mul, map_pow, seriesAt_X_eq_localW,
    ordinarySubstitution_seriesAt, map_int_rat_complex, map_sub, map_one, ordinarySubstitution_X,
    add_sub_cancel_right]
  have hW : localW t ^ (2 * M - 1) * localW t = (localW t ^ 2) ^ M := by
    rw [← pow_succ, ← pow_mul, show 2 * M - 1 + 1 = 2 * M by omega]
  rw [← hW]
  ring

theorem pow_X_dvd_liftedOrdinary_remainder {b n h M k : ℕ} (hM : 0 < M)
    (c : Fin b × Fin (n + 1) → ℤ) (x : Fin (b + h + 1) → ℚ)
    (hker : ∀ p ≤ h, ∀ l, 2 * M + 1 ≤ l → l < k → coeff l (formalRowValue c M p x) = 0)
    (t : ℂ) (ht : t ^ 2 = -1) {j : ℕ} (hj : j ≤ h) :
    X ^ k ∣ ∑ i : Fin (h + b + 1), seriesAt t (liftedCommonRow c h M (fun p ↦ rankCorrection c M p x) i) *
      liftedOrdinaryColumn h x t ht i.val j := by
  rw [liftedOrdinary_remainder hM c x t ht hj]
  change X ^ k ∣ substituteSquare t (-1) ht (map (Rat.castHom ℂ)
    (coeff (h - j) (localExp * auxiliaryRemainders c M x)))
  apply pow_X_dvd_substituteSquare ht
  rw [X_pow_dvd_iff]
  intro l hl
  rw [coeff_map, X_pow_dvd_iff.mp
    (X_pow_dvd_coeff_localExp_mul_auxiliaryRemainders c x hker (by omega)) l hl, map_zero]

end EvenBeta
