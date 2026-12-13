module

public import Ordinary.Rank

@[expose] public noncomputable section
namespace Ordinary
open Complex Real

theorem fields_eq (N : ℕ) :
    IntermediateField.adjoin AlgC (insert tau (Set.range (fun i : Fin N => difference i.val))) =
    IntermediateField.adjoin AlgC (Set.range (fun i : Fin (N+1) => values i.val)) := by
  let E := IntermediateField.adjoin AlgC (Set.range (fun i : Fin (N+1) => values i.val))
  let D := IntermediateField.adjoin AlgC
    (insert tau (Set.range (fun i : Fin N => difference i.val)))
  have he (i : Fin (N+1)) : values i.val ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  have hd (i : Fin N) : difference i.val ∈ D :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have hp : (π:ℂ) ∈ E := he 0
  have ht : tau ∈ D := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hp' : (π:ℂ) ∈ D := by
    have hm := D.div_mem (D.div_mem ht (imaginary_mem D)) (by norm_num : (2:ℂ) ∈ D)
    simpa [tau,I_ne_zero] using hm
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ (rfl | ⟨i,rfl⟩)
    · exact tau_mem E hp
    exact difference_mem E hp i.val (he i.succ)
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact hp'
  | succ j => exact entry_mem D hp' j.val (hd j)

theorem generated {m : ℕ} (x : Fin m → ℂ)
    (h : (m:Cardinal) ≤ Algebra.trdeg AlgC ↥(IntermediateField.adjoin AlgC (Set.range x))) :
    AlgebraicIndependent AlgC x := by
  let E := IntermediateField.adjoin AlgC (Set.range x)
  let y : Fin m → E := fun i => ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let S := Algebra.adjoin AlgC (Set.range y)
  have halg : Algebra.IsAlgebraic S E := by
    constructor
    rintro ⟨z,hz⟩
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact isAlgebraic_algebraMap (A:=E) (⟨y i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ : S)
    | algebraMap a =>
      exact isAlgebraic_algebraMap (A:=E) (algebraMap AlgC S a)
    | add _ _ _ _ hx hy => exact hx.add hy
    | inv _ _ hx => exact hx.inv
    | mul _ _ _ _ hx hy => exact hx.mul hy
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite AlgC y
    (by simpa using h)
  exact hb.1.map' (f:=E.val) E.val.injective

theorem independent (h : SectionThree) : AlgebraicIndependent AlgC values := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨N,hN⟩ := ht.bddAbove
  have ha := orbit_lower h N
  rw [fields_eq] at ha
  let f : t → Fin (N+1) := fun i => ⟨i.val,Nat.lt_succ_of_le (hN i.property)⟩
  exact (generated (fun i : Fin (N+1) => values i.val) ha).comp f
    (fun _ _ he => Subtype.ext (congrArg Fin.val he))

end Ordinary
