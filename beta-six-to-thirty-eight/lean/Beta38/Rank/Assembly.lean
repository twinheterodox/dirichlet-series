module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/Assembly.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Interfaces
public import Beta38.Rank.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

theorem sum_Icc_three_nineteen {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 3 19, f j = ∑ i : Fin 17, f (i.val + 3) := by
  have h : Finset.Icc 3 19 = Finset.Ico 3 20 := by ext; simp; omega
  rw [h, Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => f (3 + i)) 17]
  simp [add_comm]

theorem physL_apply {K : Type*} [Field K] (L : K[X] →ₗ[K] K) (q : K[X]) :
    physL L q = L (q.comp (C 4 * X)) := rfl

def pencil (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  rPart n + ∑ j ∈ Finset.Icc 3 19, BetaIrr.dirichletBeta (2 * j) • cPart n j

theorem pencil_apply (n : ℕ) (P : ℝ[X]) :
    pencil n P = rPart n P + ∑ j ∈ Finset.Icc 3 19, BetaIrr.dirichletBeta (2 * j) * cPart n j P := by
  simp [pencil, LinearMap.sum_apply, smul_eq_mul]

theorem natDegree_basisE_le {K : Type*} [Field K] (i : ℕ) : (basisE i : K[X]).natDegree ≤ i := by
  unfold basisE
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, le_refl]

theorem natDegree_Bpoly_le (n : ℕ) : (Bpoly n : ℝ[X]).natDegree ≤ 41 := by
  have h1 : (X * (X + 1) : ℝ[X]).natDegree ≤ 2 := by
    have h : (X + 1 : ℝ[X]) = X + C 1 := by simp
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := X + 1)
    rw [natDegree_X, h, natDegree_X_add_C] at this
    exact this
  have h2 : ∀ c : ℝ, ((X + C c) ^ 5 : ℝ[X]).natDegree ≤ 5 := by
    intro c
    rw [natDegree_pow, natDegree_X_add_C]
  have h3 : ∀ f : Fin 34 → ℝ, (∏ i : Fin 34, (X - C (f i))).natDegree ≤ 34 := by
    intro f
    rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
    simp
  unfold Bpoly
  exact natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add h1 (h2 _))) (h3 _))

theorem rankProp_of (hF : FExpansionProp) (hG : GenericRankProp) (hGram : GramRankProp)
    (hSel : MinorSelectProp) (hP : PearsonRelProp) (hC : ClassifyProp) (hI : IndepProp) :
    RankProp := by
  intro n hn
  obtain ⟨N, hN⟩ : ∃ N, Nn n = N + 1 := ⟨Nn n - 1, by unfold Nn; omega⟩
  -- the Hankel matrix is the Gram matrix of the pencil
  have hentry : ∀ i j : Fin (Nn n), Hmat n i j = pencil n (basisE i.val * basisE j.val) := by
    intro i j
    rw [Hmat, pencil_apply]
    apply hF n hn
    refine natDegree_mul_le.trans ?_
    have := natDegree_basisE_le (K := ℝ) i.val
    have := natDegree_basisE_le (K := ℝ) j.val
    have := i.isLt
    have := j.isLt
    omega
  let e : Fin (Nn n) ≃ Fin (N + 1) := finCongr hN
  have hre : Matrix.reindex e e (Hmat n) =
      Matrix.of fun i j : Fin (N + 1) => pencil n (basisE i.val * basisE j.val) := by
    ext i j
    simp [Matrix.reindex_apply, hentry, e]
  have hrank : (Hmat n).rank = (momentHankel (physL (pencil n)) N).rank := by
    rw [← Matrix.rank_reindex e e, hre, hGram]
  -- Pearson relation for the pencil
  have hrel : ∀ j : ℕ, j + 20 ≤ 2 * N →
      physL (pencil n) (pearsonOp (Bpoly n) (X ^ j)) = 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hP n hn j (by omega)
    rw [physL_apply] at h1 ⊢
    rw [pencil_apply, h1, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    have := h2 k hk
    rw [physL_apply] at this
    rw [this, mul_zero]
  -- exclusion of finite Pearson solutions
  have hexcl : ∀ U : ℝ[X] →ₗ[ℝ] ℝ, IsFinitePearson (Bpoly n) U →
      liftedInitialMoments U ≠ initialMoments (physL (pencil n)) := by
    intro U hU heq
    obtain ⟨γ, hγ⟩ := hC n hn U hU
    let g : Fin 18 → ℝ := Fin.cons 1 (fun i : Fin 17 => BetaIrr.dirichletBeta (2 * (i.val + 3)) - γ i)
    have hsum : ∑ i, g i • pieceVectors n i = 0 := by
      funext k
      have e1 := congrFun hγ k
      have e2 := congrFun heq k
      simp only [initialMoments, physL_apply, pencil_apply, sum_Icc_three_nineteen, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at e1 e2
      rw [Fin.sum_univ_succ]
      simp only [g, pieceVectors, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, initialMoments, physL_apply, one_mul,
        Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
    have := (Fintype.linearIndependent_iff.mp (hI n hn)) g hsum 0
    simp [g] at this
  have hgen := hG ℝ (physL (pencil n)) (Bpoly n) N (natDegree_Bpoly_le n) hrel hexcl
  apply hSel (Nn n) (Kn n) (Hmat n)
  rw [hrank]
  unfold Kn
  unfold Nn at hN
  omega

end Beta38.Rank
