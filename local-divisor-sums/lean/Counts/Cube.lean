module
public import Counts.Definitions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

abbrev Face := Finset ℕ
abbrev Family := Finset Face

def effect (M : Family) (K : Face) : ℤ :=
  ∑ L ∈ M, if K ⊆ L then (-1 : ℤ) ^ L.card else 0

def twice (M : Family) (T : Face) : Family :=
  M ∪ M.image (· ∪ T)

theorem effect_union {M N : Family} (h : Disjoint M N) (K : Face) :
    effect (M ∪ N) K = effect M K + effect N K := sum_union h

theorem effect_twice {M : Family} {T : Face}
    (hd : ∀ L ∈ M, Disjoint L T) (ht : (-1 : ℤ) ^ T.card = -1) (K : Face) :
    effect (twice M T) K = effect M K - effect M (K \ T) := by
  have hne : T.Nonempty := by
    by_contra! h
    simp [h] at ht
  have hsep : Disjoint M (M.image (· ∪ T)) := by
    obtain ⟨t, h⟩ := hne
    refine disjoint_left.mpr fun L hl hh ↦ ?_
    obtain ⟨U, _, rfl⟩ := mem_image.mp hh
    exact disjoint_left.mp (hd _ hl) (mem_union_right U h) h
  have hi : Set.InjOn (· ∪ T) ↑M := by
    intro L hl U hu h
    change L ∪ T = U ∪ T at h
    rw [← union_sdiff_cancel_right (hd L hl), h, union_sdiff_cancel_right (hd U hu)]
  rw [twice, effect_union hsep, sub_eq_add_neg]
  congr 1
  unfold effect
  rw [sum_image hi, ← sum_neg_distrib]
  refine sum_congr rfl fun L hl ↦ ?_
  have aux : K ⊆ L ∪ T ↔ K \ T ⊆ L := by grind
  rw [card_union_of_disjoint (hd L hl), pow_add, ht]
  simp only [aux]
  split <;> ring

theorem effect_power (J K : Face) :
    effect J.powerset K = if K = J then (-1 : ℤ) ^ J.card else 0 := by
  by_cases he : K = J
  · subst K
    rw [ite_eq_left rfl, effect, sum_eq_single_of_mem J (mem_powerset.mpr (Subset.refl J)),
      ite_eq_left (Subset.refl J)]
    exact fun L hl h ↦ ite_eq_right fun e ↦ h (Subset.antisymm (mem_powerset.mp hl) e)
  rw [ite_eq_right he]
  by_cases hs : J ⊆ K
  · exact sum_eq_zero fun L hl ↦ ite_eq_right fun e ↦
      he (Subset.antisymm (e.trans (mem_powerset.mp hl)) hs)
  obtain ⟨x, hx, hxk⟩ := not_subset.mp hs
  have eq : J.powerset = twice (J.erase x).powerset {x} := by
    conv => lhs; rw [← insert_erase hx, powerset_insert]
    simp only [twice, union_singleton]
  have hd : ∀ L ∈ (J.erase x).powerset, Disjoint L {x} := fun L hl ↦
    disjoint_singleton_right.mpr fun h ↦ notMem_erase x J (mem_powerset.mp hl h)
  have hs' : K \ {x} = K := by ext; grind
  rw [eq, effect_twice hd (by simp), hs', sub_self]

end Counts
