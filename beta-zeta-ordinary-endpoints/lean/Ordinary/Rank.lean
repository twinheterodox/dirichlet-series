module

public import Ordinary.Arithmetic

@[expose] public noncomputable section
namespace Ordinary
open Finset

variable {N : ℕ} {H : GroupData N} {V : Submodule Dyadic (Fin N → Dyadic)}

theorem detected (h : Transfer H (fun i => difference i.val)) (hb : Blocks H V)
    (i : Fin N) : ∃ u ∈ V, u i ≠ 0 := by
  by_contra! hz
  have hs := h i (absent_splits hb i hz)
  split at hs
  · obtain ⟨s,hs⟩ := hs
    have hle := Nat.le_of_dvd (by positivity) (hs (s+1))
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self s)).not_ge hle
  obtain ⟨q,hq⟩ := hs
  exact nonsplit i.val q hq

/-- Eliminate unwanted coordinates by factors of the diagonal operator. -/
theorem isolate (hb : Blocks H V) (i : Fin N) (hi : ∃ u ∈ V, u i ≠ 0)
    (s : Finset (Fin N)) (hs : i ∉ s) : ∃ u ∈ V, u i ≠ 0 ∧ ∀ j ∈ s, u j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu,h⟩ := hi
    exact ⟨u,hu,h,by simp⟩
  | @insert j s _ ih =>
    simp only [mem_insert,not_or] at hs
    obtain ⟨u,hu,h,he⟩ := ih hs.2
    refine ⟨_,V.sub_mem (stable hb u hu) (V.smul_mem (eigen 2 j) hu),?_,?_⟩
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (eigen_inj.ne hs.1)) h
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · simp
    simp [he l hl]

theorem full_kernel (hb : Blocks H V) (h : Transfer H (fun i => difference i.val)) :
    V = ⊤ := by
  have single (i : Fin N) : Pi.single i (1:Dyadic) ∈ V := by
    obtain ⟨u,hu,hi,he⟩ := isolate hb i (detected h hb i) (univ.erase i) (by simp)
    have eq : (u i)⁻¹ • u = Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      simp [hj,he j (by simp [hj])]
    exact eq ▸ V.smul_mem (u i)⁻¹ hu
  refine top_unique fun v _ => ?_
  have hv : (∑ i, v i • Pi.single i (1:Dyadic)) = v := by
    ext j
    simp [Pi.single_apply]
  exact hv ▸ V.sum_mem (fun i _ => V.smul_mem (v i) (single i))

theorem orbit_lower (h : SectionThree) (N : ℕ) :
    (↑(N+1) : Cardinal) ≤ Algebra.trdeg AlgC
      ↥(IntermediateField.adjoin AlgC (insert tau (Set.range (fun i : Fin N => difference i.val)))) := by
  obtain ⟨H,V,hb,ht,ho⟩ := h N (fun i => difference i.val) (fun i => extension i.val)
  rw [full_kernel hb ht] at ho
  simpa using ho

end Ordinary
