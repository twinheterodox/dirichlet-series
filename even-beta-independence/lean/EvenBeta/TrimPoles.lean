module

public import EvenBeta.Rows
public import EvenBeta.Laurent

@[expose] public section

/-! Trim the zero coefficient polynomials above the largest nonzero
pole order. The Laurent coefficients and bounds are unchanged. -/

namespace EvenBeta

open scoped Polynomial

theorem coeff_polePolynomial {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (i : Fin a) (j : Fin (n + 1)) : (polePolynomial c i).coeff j.val = c (i, j) := by
  simp only [polePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [show l.val ≠ j.val from fun h ↦ hl (Fin.ext h)]
  · simp

theorem exists_trim_poles {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (hc : c ≠ 0) :
    ∃ (b : ℕ) (hb : 0 < b) (hba : b ≤ a) (c' : Fin b × Fin (n + 1) → ℤ),
      (∀ ij, c' ij = c (Fin.castLE hba ij.1, ij.2)) ∧
      polePolynomial c' ⟨b - 1, by omega⟩ ≠ 0 ∧
      ∀ ν, laurentCoeff c' ν = laurentCoeff c ν := by
  classical
  let s : Finset (Fin a) := Finset.univ.filter (fun i ↦ ∃ j, c (i, j) ≠ 0)
  have hs : s.Nonempty := by
    by_contra he
    apply hc
    funext ij
    by_contra h
    exact he ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.2, h⟩⟩
  let i := s.max' hs
  let b := i.val + 1
  have hb : 0 < b := Nat.succ_pos _
  have hba : b ≤ a := i.isLt
  let c' (ij : Fin b × Fin (n + 1)) := c (Fin.castLE hba ij.1, ij.2)
  refine ⟨b, hb, hba, c', fun _ ↦ rfl, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    intro he
    apply hj
    have h' := congrArg (fun P : ℤ[X] ↦ P.coeff j.val) he
    rw [coeff_polePolynomial, Polynomial.coeff_zero] at h'
    exact h'
  · intro ν
    unfold laurentCoeff
    simp only [Fintype.sum_prod_type, c']
    let J : Fin b → Fin a := Fin.castLE hba
    let t := Finset.univ.image J
    let f (k : Fin a) := ∑ j : Fin (n + 1), laurentEntry ν k.val j.val * c (k, j)
    change (∑ k : Fin b, f (J k)) = ∑ k : Fin a, f k
    have ht : (∑ k ∈ t, f k) = ∑ k : Fin b, f (J k) :=
      Finset.sum_image (fun x _ y _ he ↦ Fin.ext (congrArg (fun k : Fin a ↦ k.val) he))
    rw [← ht]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    apply Finset.sum_eq_zero
    intro j _
    have hk' : ¬ k.val < b := by
      intro h
      exact hk (Finset.mem_image.mpr ⟨⟨k.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hj : c (k, j) = 0 := by
      by_contra he
      have hm := Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, he⟩)
      change k.val ≤ i.val at hm
      exact hk' (Nat.lt_succ_of_le hm)
    simp [hj]

end EvenBeta
