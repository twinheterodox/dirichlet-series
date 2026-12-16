module

public import Ordinary.Density

@[expose] public section
noncomputable section
namespace Ordinary
open Finset

variable {N : ℕ}

theorem arithmetic_density (H : GroupData N) (ha : Arithmetic H) (hk : Kummer H)
    (hi : Injectivity H (fun i ↦ difference i.val)) : DenseImage H :=
  image_dense ha (no_section hk hi)

theorem matrix_field (d : Fin N → ℂ) :
    IntermediateField.adjoin AlgC (entries d) =
      IntermediateField.adjoin AlgC (insert tau (Set.range d)) := by
  let D := IntermediateField.adjoin AlgC (insert tau (Set.range d))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    have ht : tau ∈ D := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    intro x hx
    change x ∈ D
    simp only [entries,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with ((rfl|rfl|rfl)|hx)|⟨i,rfl⟩
    · exact ht
    · exact D.zero_mem
    · exact D.one_mem
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
    · exact D.pow_mem ht (i.val+1)
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  apply IntermediateField.subset_adjoin
  rcases hx with rfl|hx
  · simp [entries]
  exact Or.inl (Or.inr hx)

theorem orbit_lower (h : SectionThree) (N : ℕ) :
    (↑(N+1) : Cardinal) ≤ Algebra.trdeg AlgC
      ↥(IntermediateField.adjoin AlgC (insert tau (Set.range (fun i : Fin N => difference i.val)))) := by
  obtain ⟨H,ha,hk,hi,ho⟩ := h N (fun i => difference i.val) (fun i => quotient_matrix i.val)
  rw [← matrix_field]
  exact ho (arithmetic_density H ha hk hi)

end Ordinary
