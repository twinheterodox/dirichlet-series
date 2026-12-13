module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Main.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Interfaces
public import Beta38.Arith.Interfaces
public import Beta38.Ident.Series
public import Beta38.Ident.Map

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Ident

open Polynomial

theorem negOnePow_natAbs_reflect (c : ℤ) :
    (-1 : ℝ) ^ ((-c - 1).natAbs + 1) = -(-1 : ℝ) ^ (c.natAbs + 1) := by
  rcases Int.even_or_odd c with hc | hc
  · have h1 : Even c.natAbs := Int.natAbs_even.mpr hc
    have h2 : Odd (-c - 1).natAbs :=
      Int.natAbs_odd.mpr (Int.odd_iff.mpr (by have := Int.even_iff.mp hc; omega))
    rw [pow_succ, pow_succ, h1.neg_one_pow, h2.neg_one_pow]
    ring
  · have h1 : Odd c.natAbs := Int.natAbs_odd.mpr hc
    have h2 : Even (-c - 1).natAbs :=
      Int.natAbs_even.mpr (Int.even_iff.mpr (by have := Int.odd_iff.mp hc; omega))
    rw [pow_succ, pow_succ, h1.neg_one_pow, h2.neg_one_pow]
    ring

theorem odd_coeff_zero (n : ℕ) (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ 2 * Nn n) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 34) (hodd : l % 2 = 1) :
    ∑ c ∈ window n, (-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℝ) *
      kappa n P c l = 0 := by
  apply Finset.sum_involution (fun c _ => -c - 1)
  · intro c hc
    rw [kappa_reflect (K := ℝ) n hn P hP c hc l hl, negOnePow_natAbs_reflect,
      show (-1 : ℝ) ^ (l + 1) = 1 from Even.neg_one_pow (by rw [Nat.even_iff]; omega)]
    ring
  · intro c _ _
    omega
  all_goals
    intro c hc
    simp only [window, Finset.mem_Ico] at hc ⊢
    omega

theorem even_coeff (n : ℕ) (P : ℝ[X]) (j : ℕ) (hj : 3 ≤ j) :
    ∑ c ∈ window n, (-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (2 * j - 4 + 4) *
      ((2 * j - 4 + 3).choose 4 : ℝ) * kappa n P c (2 * j - 4) = cPart n j P := by
  rw [show 2 * j - 4 + 4 = 2 * j by omega, show 2 * j - 4 + 3 = 2 * j - 1 by omega]
  simp only [cPart, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]

theorem sum_Icc_parity (g : ℕ → ℝ) (hodd : ∀ l ∈ Finset.Icc 1 34, l % 2 = 1 → g l = 0) :
    ∑ l ∈ Finset.Icc 1 34, g l = ∑ j ∈ Finset.Icc 3 19, g (2 * j - 4) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 34) (fun l => l % 2 = 0)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun l => ¬ l % 2 = 0) (Finset.Icc 1 34))
    (fun l hl => hodd l (Finset.mem_filter.mp hl).1
      (by have := (Finset.mem_filter.mp hl).2; omega)), add_zero]
  apply Finset.sum_nbij' (fun l => (l + 4) / 2) (fun j => 2 * j - 4)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    congr 1
    omega

theorem fExpansion : FExpansionProp := by
  intro n hn P hP
  rw [F_raw n hn P hP]
  have hr : rPart n P = -∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34,
      (-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℝ) *
        partialBeta ((bN n : ℤ) - c).toNat (l + 4) * kappa n P c l := by
    simp only [rPart, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
  have hA : ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, BetaIrr.dirichletBeta (l + 4) *
      ((-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℝ) * kappa n P c l) =
      ∑ j ∈ Finset.Icc 3 19, BetaIrr.dirichletBeta (2 * j) * cPart n j P := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [sum_Icc_parity _ (fun l hl hodd => by
      rw [odd_coeff_zero n hn P hP l hl hodd, mul_zero])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [even_coeff n P j hj2, show 2 * j - 4 + 4 = 2 * j by omega]
  rw [hr, ← hA, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem sum_fin_add_three {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ k : Fin m, g (k.val + 3) = ∑ j ∈ Finset.Icc 3 (m + 2), g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

theorem ratIdent : Arith.RatIdentProp := by
  intro z hz n hn
  ext i j
  simp only [Matrix.map_apply, Hmat, Arith.ratMat]
  have hQ : (basisE (K := ℝ) i.val * basisE j.val) =
      (basisE (K := ℚ) i.val * basisE j.val).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_mul, basisE_map', basisE_map']
  have hdeg : (basisE (K := ℝ) i.val * basisE j.val).natDegree ≤ 2 * Nn n := by
    refine natDegree_mul_le.trans ?_
    have := basisE_natDegree_le (K := ℝ) i.val
    have := basisE_natDegree_le (K := ℝ) j.val
    have := i.isLt
    have := j.isLt
    omega
  have hs : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Icc 3 19, g j = ∑ k : Fin 17, g (k.val + 3) :=
    fun g => (sum_fin_add_three 17 g).symm
  rw [fExpansion n hn _ hdeg, hs, hQ, rPart_map']
  simp only [cPart_map', hz]
  push_cast
  simp [eq_ratCast]

end Beta38.Ident
