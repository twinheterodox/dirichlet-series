module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace EvenBetaCounts

open Polynomial

noncomputable def poleFactor {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (S : ℕ) (i : Fin n) : Polynomial K := (X - C (x i)) ^ S

noncomputable def otherPoleFactors {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (S : ℕ) (i : Fin n) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i, poleFactor x S j

private theorem coprime_other {K : Type*} [Field K] {n S : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (i : Fin n) :
    IsCoprime (poleFactor x S i) (otherPoleFactors x S i) := by
  apply IsCoprime.prod_right
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  exact ((isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hji.symm)))).pow_left).pow_right

private theorem degree_other {K : Type*} [Field K] {n S : ℕ} (x : Fin n → K) (i : Fin n) :
    (otherPoleFactors x S i).natDegree = (n - 1) * S := by
  classical
  rw [otherPoleFactors, natDegree_prod_of_monic]
  · simp only [poleFactor, natDegree_pow, natDegree_X_sub_C, mul_one,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_id]
  · exact fun j _ ↦ (monic_X_sub_C (x j)).pow S

/-- Algebraic partial fractions via dimension and coprime factors. The power
in the numerator at pole `i` is indexed by `Fin S` in increasing order. -/
theorem exists_partial_fraction_numerators {K : Type*} [Field K] {n S : ℕ}
    (x : Fin n → K) (hx : Function.Injective x) (P : Polynomial K)
    (hP : P.degree < (n * S : ℕ)) :
    ∃ c : Fin n → Fin S → K,
      P = ∑ i, otherPoleFactors x S i * ∑ j, c i j • (X - C (x i)) ^ (j : ℕ) := by
  classical
  by_cases h0 : n * S = 0
  · have hP0 : P = 0 := by
      by_contra hn
      rw [h0, degree_eq_natDegree hn] at hP
      exact (not_lt_of_ge (by exact_mod_cast Nat.zero_le P.natDegree)) hP
    exact ⟨fun _ _ ↦ 0, by simp [hP0]⟩
  have hS : 0 < S := by by_contra hh; simp [show S = 0 by omega] at h0
  let L : (Fin n → Fin S → K) →ₗ[K] Polynomial K := LinearMap.lsum K (fun _ : Fin n ↦ Fin S → K) K
    (fun i ↦ (LinearMap.mulLeft K (otherPoleFactors x S i)).comp
      (Fintype.linearCombination K (fun j : Fin S ↦ (X - C (x i)) ^ (j : ℕ))))
  have hL (c : Fin n → Fin S → K) : L c =
      ∑ i, otherPoleFactors x S i * ∑ j, c i j • (X - C (x i)) ^ (j : ℕ) := by
    simp only [L, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Fintype.linearCombination_apply, LinearMap.mulLeft_apply]
  have hpoly (c : Fin n → Fin S → K) (i : Fin n) :
      (∑ j : Fin S, c i j • (X - C (x i)) ^ (j : ℕ)).natDegree ≤ S-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_smul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact Nat.le_sub_one_of_lt j.isLt
  have hb (c : Fin n → Fin S → K) : L c ∈ degreeLT K (n*S) := by
    rw [mem_degreeLT, hL]
    by_cases hz : (∑ i, otherPoleFactors x S i * ∑ j : Fin S,
      c i j • (X - C (x i)) ^ (j : ℕ)) = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    apply (natDegree_lt_iff_degree_lt hz).mp
    have hnd : 0 < n := by by_contra hn; simp [show n = 0 by omega] at h0
    have he : (n-1)*S + (S-1) < n*S := by
      have h := Nat.sub_add_cancel (show 1 ≤ n from hnd)
      have hn := congrArg (fun k : ℕ ↦ k*S) h
      rw [Nat.add_mul, one_mul] at hn
      omega
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_) he
    exact natDegree_mul_le.trans (by rw [degree_other]; exact Nat.add_le_add_left (hpoly c i) _)
  let T := L.codRestrict (degreeLT K (n*S)) hb
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hz : L c = 0 := congrArg Subtype.val hc
    rw [hL] at hz
    funext i
    let F (j : Fin n) := otherPoleFactors x S j * ∑ k : Fin S,
      c j k • (X - C (x j)) ^ (k : ℕ)
    change ∑ j, F j = 0 at hz
    have hdiv : poleFactor x S i ∣ ∑ j ∈ Finset.univ.erase i, F j := by
      apply Finset.dvd_sum
      intro j hj
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
        ⟨hji, Finset.mem_univ _⟩)) _
    have he := (Finset.sum_erase_add Finset.univ F (Finset.mem_univ i)).trans hz
    rw [← neg_eq_of_add_eq_zero_left he, dvd_neg] at hdiv
    have hpi := (coprime_other hx (S := S) i).dvd_of_dvd_mul_left hdiv
    have hs : (∑ k : Fin S, c i k • (X - C (x i)) ^ (k : ℕ)) = 0 := by
      by_contra hs
      have hh := natDegree_le_of_dvd hpi hs
      rw [poleFactor, natDegree_pow, natDegree_X_sub_C, mul_one] at hh
      have := hpoly c i
      omega
    have hh := congrArg (fun p : Polynomial K ↦ taylorAlgHom (x i) p) hs
    have heq : ∑ k : Fin S, c i k • (X : Polynomial K) ^ (k : ℕ) = 0 := by
      simpa only [map_sum, map_smul, map_pow, taylorAlgHom_apply, taylor_X_sub_C, map_zero] using hh
    funext j
    have hcoef := congrArg (fun p : Polynomial K ↦ lcoeff K (j : ℕ) p) heq
    simp only [map_sum, map_smul, lcoeff_apply, coeff_X_pow, coeff_zero, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at hcoef
    rw [Finset.sum_eq_single j] at hcoef
    · simpa using hcoef
    · intro k _ hk
      have hjk : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      simp [hjk]
    · simp
  have hrank : Module.finrank K (Fin n → Fin S → K) = n * S := by
    have he : (Fin n → Fin S → K) ≃ₗ[K] ((Fin n × Fin S) → K) :=
      { toFun := fun f p ↦ f p.1 p.2
        invFun := fun f i j ↦ f (i,j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [he.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let _ : Module.Finite K (degreeLT K (n*S)) :=
    Module.Finite.of_surjective _ (degreeLTEquiv K (n*S)).symm.surjective
  have hsurj := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hinj).trans
      (hrank.trans ((degreeLTEquiv K (n*S)).finrank_eq.trans (Module.finrank_fin_fun K)).symm)))
  obtain ⟨c, hc⟩ := hsurj (⟨P, mem_degreeLT.mpr hP⟩ : degreeLT K (n*S))
  exact ⟨c, (congrArg Subtype.val hc).symm.trans (hL c)⟩

end EvenBetaCounts
