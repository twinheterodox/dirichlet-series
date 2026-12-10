module

public import EvenBeta.HomogeneousLocal
public import EvenBeta.LaurentMoments
public import EvenBeta.Rows

@[expose] public section

/-! The polynomial row common to the rank calculation. Its values on
the two logarithmic columns at the square roots of one inherit the
exact Laurent vanishing. -/

namespace EvenBeta

open scoped Polynomial
open PowerSeries

/-- The first entries are the Taylor corrections. The remaining entries
come from the pole polynomials after clearing the quadratic substitution. -/
noncomputable def liftedCommonRow {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (h M : ℕ) (T : ℕ → ℚ[X]) (i : Fin (h + b + 1)) : ℂ[X] :=
  if hi : i.val ≤ h then
    (T (h - i.val)).map (Rat.castHom ℂ) |>.comp (Polynomial.X ^ 2)
  else
    Polynomial.X ^ (2 * M - 1) *
      ((polePolynomial c ⟨i.val - h - 1, by omega⟩).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2)

theorem natDegree_liftedCommonRow_le {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (h M : ℕ) (hM : 0 < M) (T : ℕ → ℚ[X]) (hT : ∀ p ≤ h, (T p).natDegree ≤ 2 * M)
    (i : Fin (h + b + 1)) :
    (liftedCommonRow c h M T i).natDegree ≤ if i.val ≤ h then 4 * M else 2 * (M + n) - 1 := by
  unfold liftedCommonRow
  split
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have he := (Polynomial.natDegree_map_le (f := Rat.castHom ℂ) (p := T (h - i.val))).trans
      (hT _ (by omega))
    omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have he := (Polynomial.natDegree_map_le (f := Int.castRingHom ℂ)).trans
      (natDegree_polePolynomial_le c ⟨i.val - h - 1, by omega⟩)
    omega

theorem X_pow_dvd_liftedCommonRow {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (h M : ℕ) (T : ℕ → ℚ[X]) (i : Fin (h + b + 1)) :
    Polynomial.X ^ (if i.val ≤ h then 0 else 2 * M - 1) ∣ liftedCommonRow c h M T i := by
  unfold liftedCommonRow
  split
  · simp [*]
  · simp [*, dvd_mul_right]

theorem liftedCommonRow_last_ne_zero {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (h M : ℕ) (T : ℕ → ℚ[X]) (hb : 0 < b) (hp : polePolynomial c ⟨b - 1, by omega⟩ ≠ 0) :
    liftedCommonRow c h M T (Fin.last (h + b)) ≠ 0 := by
  have hi : ¬(Fin.last (h + b)).val ≤ h := by simp; omega
  rw [liftedCommonRow, dite_eq_right hi]
  refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
  have he : (Fin.last (h + b)).val - h - 1 = b - 1 := by simp
  simp only [he]
  rw [ne_eq, Polynomial.comp_eq_zero_iff]
  have hmap := (Polynomial.map_ne_zero_iff (by intro i j h; change (i : ℂ) = (j : ℂ) at h; exact_mod_cast h : Function.Injective (Int.castRingHom ℂ))).mpr hp
  refine not_or.mpr ⟨hmap, fun hz ↦ ?_⟩
  have hd := congrArg Polynomial.natDegree hz.2
  simp at hd

theorem sum_lifted_columns {A : Type*} [AddCommMonoid A] (h b : ℕ)
    (f : Fin (h + b + 1) → A) :
    ∑ i, f i = (∑ i : Fin (h + 1), f ⟨i.val, by have := i.isLt; omega⟩) +
      ∑ j : Fin b, f ⟨h + 1 + j.val, by have := j.isLt; omega⟩ := by
  let e : Fin (h + b + 1) ≃ Fin ((h + 1) + b) := finCongr (by omega)
  have he := Fintype.sum_equiv e f (fun i ↦ f (e.symm i)) (by simp)
  rw [he, Fin.sum_univ_add]
  rfl

private theorem seriesAt_polePolynomial_one {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ)
    (j : Fin b) :
    seriesAt (1 : ℂ) ((polePolynomial c j).map (Int.castRingHom ℂ)) =
      ∑ l : Fin (n + 1), C (c (j, l) : ℂ) * (1 + X) ^ l.val := by
  simp only [polePolynomial, Polynomial.map_sum, Polynomial.map_monomial, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, seriesAt_C,
    seriesAt_X_eq_localW, localW]
  rw [map_one (PowerSeries.C : ℂ →+* PowerSeries ℂ)]
  exact congrArg (fun a : PowerSeries ℂ ↦ C (c (j, l) : ℂ) * a ^ l.val) (add_comm _ _)

private theorem map_logarithmicMoments {b n : ℕ} (c : Fin b × Fin (n + 1) → ℤ) :
    map (Rat.castHom ℂ) (logarithmicMoments c) =
      ∑ j : Fin b, seriesAt (1 : ℂ) ((polePolynomial c j).map (Int.castRingHom ℂ)) *
        dividedPower (-log ℂ) j.val := by
  simp only [logarithmicMoments, logarithmicTerm, map_sum, map_mul, map_C, map_neg,
    map_pow, map_add, map_one, map_X, map_log, Fintype.sum_prod_type, seriesAt_polePolynomial_one,
    dividedPower, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  change C (((c (j, l) : ℚ) : ℂ)) * _ = _
  push_cast
  simp only [map_inv₀, map_natCast]
  ring

theorem liftedCommonRow_homogeneous_remainder {b n : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (h M : ℕ) (T : ℕ → ℚ[X])
    (t : ℂ) (ht : t ^ 2 = 1) :
    (∑ i, seriesAt t (liftedCommonRow c h M T i) * homogeneousColumn h t ht i) =
      localW t ^ (2 * M - 1) * substituteSquare t 1 ht (map (Rat.castHom ℂ) (logarithmicMoments c)) := by
  rw [sum_lifted_columns h b, map_logarithmicMoments, map_sum, Finset.mul_sum]
  have hzero : (∑ i : Fin (h + 1), seriesAt t (liftedCommonRow c h M T ⟨i.val, by
      have := i.isLt; omega⟩) * homogeneousColumn (d := h + b) h t ht ⟨i.val, by have := i.isLt; omega⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [homogeneousColumn, ite_eq_left (show i.val ≤ h by have := i.isLt; omega), mul_zero]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hidx : h + 1 + j.val - h - 1 = j.val := by omega
  have hj : ¬(⟨h + 1 + j.val, by have := j.isLt; omega⟩ : Fin (h + b + 1)).val ≤ h := by
    change ¬h + 1 + j.val ≤ h
    omega
  rw [liftedCommonRow, dite_eq_right hj, homogeneousColumn, ite_eq_right hj]
  simp only [hidx, map_mul, map_pow, seriesAt_X_eq_localW, substituteSquare_seriesAt,
    dividedPower, substituteSquare_C, localNegLogSquare, mul_assoc]

theorem pow_X_sub_C_dvd_liftedCommonRow_det {b n m : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (h M : ℕ) (T : ℕ → ℚ[X]) (hb : 0 < b)
    (t : ℂ) (ht : t ^ 2 = 1) (hz : ∀ k < m, laurentCoeff c k = 0) :
    (Polynomial.X - Polynomial.C t) ^ m ∣ liftedDeterminant h (liftedCommonRow c h M T) := by
  apply pow_X_sub_C_dvd_liftedDeterminant_homogeneous (by omega)
    (liftedCommonRow c h M T) t ht
  rw [liftedCommonRow_homogeneous_remainder c h M T t ht]
  apply dvd_mul_of_dvd_right (pow_X_dvd_substituteSquare ht ?_)
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [coeff_map, moments_vanishing_of_laurent c hz k hk, map_zero]

end EvenBeta
