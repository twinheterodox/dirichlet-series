module

public import Ordinary.Image

@[expose] public noncomputable section
namespace Ordinary
open Finset
variable {N : ℕ} {H : GroupData N}

/-- Eliminate unwanted coordinates by factors of the diagonal operator. -/
theorem isolate (hb : Arithmetic H) (i : Fin N) (hi : ∃ u ∈ space H, u i ≠ 0)
    (s : Finset (Fin N)) (hs : i ∉ s) : ∃ u ∈ space H, u i ≠ 0 ∧ ∀ j ∈ s, u j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu,h⟩ := hi
    exact ⟨u,hu,h,by simp⟩
  | @insert j s _ ih =>
    simp only [mem_insert,not_or] at hs
    obtain ⟨u,hu,h,he⟩ := ih hs.2
    obtain ⟨t,v,hv,hne⟩ := hb.separate (i.val+1) (j.val+1)
      (fun eq ↦ hs.1 (Fin.ext (Nat.add_right_cancel eq)))
    refine ⟨_,(space H).sub_mem (hb.stable hv hu) ((space H).smul_mem (eigen t j) hu),?_,?_⟩
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (hne)) h
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · simp
    simp [he l hl]

theorem full_kernel (hb : Arithmetic H) (h : ∀ i, ¬SplitsAt H i) :
    space H = ⊤ := by
  have single (i : Fin N) : Pi.single i (1:Dyadic) ∈ space H := by
    obtain ⟨w,hw,hw'⟩ := hb.detected i (h i)
    obtain ⟨u,hu,hi,he⟩ := isolate hb i ⟨w,Submodule.subset_span hw,hw'⟩ (univ.erase i) (by simp)
    have eq : (u i)⁻¹ • u = Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      simp [hj,he j (by simp [hj])]
    exact eq ▸ (space H).smul_mem (u i)⁻¹ hu
  refine top_unique fun v _ => ?_
  have hv : (∑ i, v i • Pi.single i (1:Dyadic)) = v := by
    ext j
    simp [Pi.single_apply]
  exact hv ▸ (space H).sum_mem (fun i _ => (space H).smul_mem (v i) (single i))

end Ordinary
