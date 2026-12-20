module

public import BetaRecovery.FixedData

@[expose] public section
noncomputable section
namespace BetaRecovery
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem tail_rewrite : evenValues '' Set.Ioi 0 = Set.range fun h : ℕ => beta (2*h+4) := by
  ext x
  constructor
  · rintro ⟨n,hn,rfl⟩
    change 0 < n at hn
    exact ⟨n-1, congrArg beta (by omega)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,Nat.succ_pos _, congrArg beta (by omega)⟩

theorem independent_tail (goel : AlgebraicIndependent ℚ evenValues) :
    Transcendental tailField (beta 2) := by
  have h := goel.transcendental_adjoin (s := Set.Ioi 0) (i := 0) (by simp)
  exact h.extendScalars (IntermediateField.adjoin ℚ (evenValues '' Set.Ioi 0))

theorem same_field
    (h : ∀ K : Submodule ℚ ℝ, 1 ∈ K →
      ((∀ j, actual 1 (j+1) ∈ K ∧ actual 2 (j+2) ∈ K) ↔ ∀ i, beta (2*i+4) ∈ K)) :
    sumField = tailField := by
  unfold sumField tailField
  rw [tail_rewrite]
  let V := Set.range fun i : ℕ => beta (2*i+4)
  let S := Set.range (fun j => actual 1 (j+1)) ∪ Set.range (fun j => actual 2 (j+2))
  have included (T : Set ℝ) : T ⊆ ↑(IntermediateField.adjoin ℚ T) := subset_adjoin _ _
  apply le_antisymm
  · have a := (h (IntermediateField.adjoin ℚ V).toSubalgebra.toSubmodule
      (one_mem (IntermediateField.adjoin ℚ V))).mpr (fun i => included V ⟨i,rfl⟩)
    apply adjoin_le_iff.mpr
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (a i).1
    · exact (a i).2
  · have a := (h (IntermediateField.adjoin ℚ S).toSubalgebra.toSubmodule
      (one_mem (IntermediateField.adjoin ℚ S))).mp (fun i => ⟨included S (.inl ⟨i,rfl⟩),included S (.inr ⟨i,rfl⟩)⟩)
    apply adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    exact a i

end BetaRecovery
