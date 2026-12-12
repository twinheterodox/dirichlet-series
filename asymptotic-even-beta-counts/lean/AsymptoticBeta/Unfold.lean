module

public import AsymptoticBeta.Tails
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Topology
variable {T : Finset ℚ}

abbrev Stable (T : Finset ℚ) := ∀ t ∈ T, 1-t ∈ T
abbrev Side (T : Finset ℚ) := ↥T × ℕ

def plus (k : ℕ) (a : Side T) : Atom T := (a.1, (k:ℤ)+a.2)
def minus (hr : Stable T) (k : ℕ) (a : Side T) : Atom T :=
  (⟨1-a.1.val,hr _ a.1.property⟩,-((k:ℤ)+a.2)-1)

def both (hr : Stable T) (k : ℕ) : Side T ⊕ Side T → Atom T :=
  Sum.elim (plus k) (minus hr k)

theorem both_inj (hr : Stable T) (k : ℕ) : Function.Injective (both hr k) := by
  rintro (⟨t,i⟩|⟨t,i⟩) (⟨u,j⟩|⟨u,j⟩) h <;>
    simp only [both,Sum.elim_inl,Sum.elim_inr,plus,minus,Prod.mk.injEq] at h
  · have he : i = j := by omega
    rw [he,h.1]
  · omega
  · omega
  · have he : i = j := by omega
    have ht : t = u := Subtype.ext (sub_right_inj.mp
      (show 1-t.val = 1-u.val from congrArg Subtype.val h.1))
    rw [he,ht]

theorem both_support (hr : Stable T) (k : ℕ) {f : Atom T → ℝ}
    (h0 : ∀ a : Atom T, -(k:ℤ) ≤ a.2 → a.2 < (k:ℤ) → f a = 0) :
    ∀ a ∉ Set.range (both hr k), f a = 0 := by
  rintro ⟨t,i⟩ hn
  by_cases h : (k:ℤ) ≤ i
  · exact False.elim (hn ⟨Sum.inl (t,(i-k).toNat),by
      simp only [both,Sum.elim_inl,plus,Prod.mk.injEq,true_and];omega⟩)
  by_cases h' : i < -(k:ℤ)
  · refine False.elim (hn ⟨Sum.inr (⟨1-t.val,hr _ t.property⟩,(-i-k-1).toNat),?_⟩)
    simp only [both,Sum.elim_inr,minus,Prod.mk.injEq,sub_sub_cancel,true_and]
    omega
  exact h0 _ (not_lt.mp h') (not_le.mp h)

theorem both_limit (hr : Stable T) (k : ℕ) {f : Atom T → ℝ}
    (h0 : ∀ a : Atom T, -(k:ℤ) ≤ a.2 → a.2 < (k:ℤ) → f a = 0) (hf : Summable f) :
    Tendsto (fun N ↦ ∑ t : ↥T, ∑ j ∈ range N, (f (plus k (t,j)) + f (minus hr k (t,j))))
      atTop (𝓝 (∑' a, f a)) := by
  have h := hf.comp_injective (both_inj hr k)
  have hp : Summable (f ∘ plus k) := h.comp_injective Sum.inl_injective
  have hm : Summable (f ∘ minus hr k) := h.comp_injective Sum.inr_injective
  have hsum : HasSum (f ∘ both hr k)
      ((∑' a, (f ∘ plus k) a) + ∑' a, (f ∘ minus hr k) a) := HasSum.sum hp.hasSum hm.hasSum
  have he := ((both_inj hr k).hasSum_iff (both_support hr k h0)).mp hsum
  rw [he.tsum_eq,← hp.tsum_add hm]
  have hprod := (hp.add hm).tsum_prod
  rw [hprod,tsum_fintype]
  exact tendsto_finsetSum univ fun t _ ↦ ((hp.add hm).prod_factor t).tendsto_sum_tsum_nat

end AsymptoticBeta
