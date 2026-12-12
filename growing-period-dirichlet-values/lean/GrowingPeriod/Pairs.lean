module

public import GrowingPeriod.Grids
public import Mathlib.Data.ZMod.Units

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Finset

def pair5 (r : Bool) (z : ZMod 5) : Prop :=
  if r then z = 1 ∨ z = -1 else z = 2 ∨ z = -2

namespace Selected
variable {q : ℕ} {r : Bool} {t : ℚ}

theorem pair_neg (r : Bool) (x : ZMod 5) : pair5 r (-x) ↔ pair5 r x := by
  revert r x
  unfold pair5
  decide +kernel

theorem pair_other (r : Bool) (x : ZMod 5) (h : x ≠ 0) (hx : ¬pair5 r x) :
    pair5 (!r) x := by
  revert hx h
  revert r x
  unfold pair5
  decide +kernel

theorem pair_ne (r : Bool) (x : ZMod 5) (h : pair5 r x) : x ≠ 0 := by
  revert h
  revert r x
  unfold pair5
  decide +kernel

theorem pair_swap (r : Bool) (x : ZMod 5) (hx : pair5 r x) : ¬pair5 r (2*x) := by
  revert hx
  revert r x
  unfold pair5
  decide +kernel

open scoped Classical in
def halfRow (r : Bool) (q : ℕ) :=
  ((range q).filter fun a ↦ q.Coprime a ∧ pair5 r a).image fun a : ℕ ↦ (a:ℚ)/q

theorem half_mem : t ∈ halfRow r q ↔
    ∃ a : ℕ, a < q ∧ q.Coprime a ∧ pair5 r a ∧ (a:ℚ)/q = t := by
  simp only [halfRow,mem_image,mem_filter,mem_range,and_assoc]

theorem half_row (ht : t ∈ halfRow r q) : t ∈ row q := by
  obtain ⟨a,ha,hc,_,rfl⟩ := half_mem.mp ht
  exact mem_row.mpr ⟨a,ha,hc,rfl⟩

theorem half_pos (ht : t ∈ halfRow r q) : 0 < t ∧ t < 1 := by
  obtain ⟨a,ha,_,h,rfl⟩ := half_mem.mp ht
  have hp : 0 < q := by omega
  have ha' : 0 < a := Nat.pos_of_ne_zero fun e ↦ pair_ne r _ h (by rw [e,Nat.cast_zero])
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩

theorem half_reflect (hq : 5 ∣ q) (ht : t ∈ halfRow r q) : 1-t ∈ halfRow r q := by
  obtain ⟨a,ha,hc,h,rfl⟩ := half_mem.mp ht
  have hp : 0 < q := by omega
  have ha' : 0 < a := Nat.pos_of_ne_zero fun e ↦ pair_ne r _ h (by rw [e,Nat.cast_zero])
  refine half_mem.mpr ⟨q-a,by omega,(Nat.coprime_self_sub_right ha.le).mpr hc,?_,?_⟩
  · rw [Nat.cast_sub ha.le,(ZMod.natCast_eq_zero_iff ..).mpr hq,zero_sub,pair_neg]
    exact h
  · rw [Nat.cast_sub ha.le]
    field_simp

theorem half_card (r : Bool) (hq : 5 ∣ q) (hp : 0 < q) :
    (halfRow r q).card ≤ q.totient / 2 := by
  classical
  let : NeZero q := ⟨hp.ne'⟩
  let u := ZMod.unitsMap hq
  let S := univ.filter fun a : (ZMod q)ˣ ↦ pair5 r (u a)
  have hsub : halfRow r q ⊆ S.image (fun a : (ZMod q)ˣ ↦ ((a:ZMod q).val:ℚ)/q) := by
    intro t ht
    obtain ⟨a,ha,hc,h,rfl⟩ := half_mem.mp ht
    refine mem_image.mpr ⟨ZMod.unitOfCoprime a hc.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa [u,ZMod.unitsMap_def,-ZMod.castHom_apply] using h
    · rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt ha]
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hq (ZMod.unitOfCoprime 2 (by decide))
  have he : (u v:ZMod 5) = 2 := by simp [u,hv]
  have hd : Disjoint S (S.image (v*·)) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hm : pair5 r (u (v*a)) := (mem_filter.mp hx).2
    rw [map_mul,Units.val_mul,he] at hm
    exact pair_swap _ _ (mem_filter.mp ha).2 hm
  have hl := card_le_univ (S ∪ S.image (v*·))
  rw [card_union_of_disjoint hd,card_image_of_injective _ (mul_right_injective v),
    ZMod.card_units_eq_totient] at hl
  exact (card_le_card hsub).trans (card_image_le.trans (by omega))

end Selected
end GrowingPeriod
