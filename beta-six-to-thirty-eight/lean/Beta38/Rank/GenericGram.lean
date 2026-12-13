module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/GenericGram.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

variable {K : Type*} [Field K]

theorem polynomial_finite_expansion (m : ℕ) (q : K[X]) (hq : q.natDegree ≤ m) :
    q = ∑ i : Fin (m + 1), C (q.coeff i.val) * X ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) (m + 1)]
  simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact q.as_sum_range' (m + 1) (by omega)

def polynomialCoefficientMatrix (m : ℕ) (q : Fin (m + 1) → K[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun i j => (q j).coeff i.val

theorem momentGram_change_of_basis (L : K[X] →ₗ[K] K) (m : ℕ)
    (q : Fin (m + 1) → K[X]) (hq : ∀ i, (q i).natDegree ≤ m) :
    (Matrix.of fun i j => L (q i * q j)) =
      (polynomialCoefficientMatrix m q).transpose * momentHankel L m *
        polynomialCoefficientMatrix m q := by
  ext i j
  rw [Matrix.of_apply]
  conv_lhs => rw [polynomial_finite_expansion m (q i) (hq i),
    polynomial_finite_expansion m (q j) (hq j)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, momentHankel, polynomialCoefficientMatrix,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [show (C ((q i).coeff a.val) * X ^ a.val) * (C ((q j).coeff b.val) * X ^ b.val) =
      (((q i).coeff a.val) * ((q j).coeff b.val)) • X ^ (a.val + b.val) by
        rw [Polynomial.smul_eq_C_mul, map_mul, pow_add]; ring,
    map_smul]
  simp only [smul_eq_mul]
  ring

theorem polynomialCoefficientMatrix_det_ne_zero (m : ℕ) (q : Fin (m + 1) → K[X])
    (hdeg : ∀ i : Fin (m + 1), (q i).natDegree ≤ i.val)
    (hlead : ∀ i : Fin (m + 1), (q i).coeff i.val ≠ 0) :
    (polynomialCoefficientMatrix m q).det ≠ 0 := by
  have htri : (polynomialCoefficientMatrix m q).IsUpperTriangular := by
    intro i j hij
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (hdeg j) hij
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hlead i)

theorem gram_rank_of_triangular (L : K[X] →ₗ[K] K) (m : ℕ) (q : Fin (m + 1) → K[X])
    (hdeg : ∀ i : Fin (m + 1), (q i).natDegree ≤ i.val)
    (hlead : ∀ i : Fin (m + 1), (q i).coeff i.val ≠ 0) :
    (Matrix.of fun i j => L (q i * q j)).rank = (momentHankel L m).rank := by
  have hq : ∀ i : Fin (m + 1), (q i).natDegree ≤ m := fun i => (hdeg i).trans (by omega)
  have hP := polynomialCoefficientMatrix_det_ne_zero m q hdeg hlead
  rw [momentGram_change_of_basis L m q hq,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hP,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by rwa [Matrix.det_transpose])]

theorem C_mul_monic_triangular {c : K} (hc : c ≠ 0) {P : K[X]} (hP : P.Monic) {i : ℕ}
    (hi : P.natDegree = i) : (C c * P).natDegree ≤ i ∧ (C c * P).coeff i ≠ 0 := by
  refine ⟨(Polynomial.natDegree_C_mul_le c P).trans hi.le, ?_⟩
  rw [Polynomial.coeff_C_mul, ← hi, Polynomial.coeff_natDegree, hP.leadingCoeff, mul_one]
  exact hc

theorem basisE_triangular [CharZero K] (i : ℕ) :
    (basisE i : K[X]).natDegree ≤ i ∧ (basisE i : K[X]).coeff i ≠ 0 := by
  have hmon : (∏ a ∈ Finset.range i, (X - C (((a : K) + 1 / 2) ^ 2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)
  have hdeg : (∏ a ∈ Finset.range i, (X - C (((a : K) + 1 / 2) ^ 2))).natDegree = i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hc : (1 / ((2 * i).factorial : K)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact C_mul_monic_triangular hc hmon hdeg

theorem physL_X_pow (L : K[X] →ₗ[K] K) (k : ℕ) :
    physL L (X ^ k) = L ((C 4 * X) ^ k) := by
  change L ((X ^ k).comp (C 4 * X)) = _
  rw [Polynomial.X_pow_comp]

theorem momentHankel_physL (L : K[X] →ₗ[K] K) (N : ℕ) :
    momentHankel (physL L) N = Matrix.of fun i j : Fin (N + 1) =>
      L ((C 4 * X) ^ i.val * (C 4 * X) ^ j.val) := by
  ext i j
  rw [Matrix.of_apply, ← pow_add]
  exact physL_X_pow L _

theorem scaledMonomial_triangular [CharZero K] (i : ℕ) :
    ((C 4 * X : K[X]) ^ i).natDegree ≤ i ∧ ((C 4 * X : K[X]) ^ i).coeff i ≠ 0 := by
  rw [mul_pow, ← Polynomial.C_pow]
  exact C_mul_monic_triangular (pow_ne_zero _ (by norm_num)) (Polynomial.monic_X_pow i)
    (Polynomial.natDegree_X_pow i)

theorem gramRank_generic [CharZero K] (L : K[X] →ₗ[K] K) (N : ℕ) :
    (Matrix.of fun i j : Fin (N + 1) => L (basisE i.val * basisE j.val)).rank =
      (momentHankel (physL L) N).rank := by
  rw [gram_rank_of_triangular L N (fun i => basisE i.val)
      (fun i => (basisE_triangular i.val).1) (fun i => (basisE_triangular i.val).2),
    momentHankel_physL,
    gram_rank_of_triangular L N (fun i => (C 4 * X) ^ i.val)
      (fun i => (scaledMonomial_triangular i.val).1) (fun i => (scaledMonomial_triangular i.val).2)]

end Beta38.Rank
