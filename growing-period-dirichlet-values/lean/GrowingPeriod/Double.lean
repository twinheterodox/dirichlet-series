module

public import GrowingPeriod.Grids

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset
variable {P : Primes} {X : ℝ}

theorem omit_two (P : Primes) : Disjoint (P.erase two) {two} := by simp

theorem restore_two (h : two ∈ P) : P.erase two ∪ {two} = P := by
  rw [union_comm,singleton_union,insert_erase h]

theorem width_eq (h : two ∈ P) : width (P.erase two) {two} = width P ∅ := by
  rw [width,width,restore_two h,union_empty]

theorem twice_boost (P : Primes) {d : ℕ} (hd : 1 < d) :
    2 * boost (P.erase two) d ≤ d := by
  by_cases he : d = 2
  · subst d
    have hb : boost (P.erase two) 2 = 1 := by
      unfold boost
      apply prod_eq_one
      intro p hp
      have hn : ¬p.val ∣ 2 := fun h ↦ (mem_erase.mp hp).1 (Subtype.ext
        (le_antisymm (Nat.le_of_dvd (by decide) h) p.property.two_le))
      simp [hn]
    norm_num [hb]
  have ht : 2 ≤ d.totient := by
    by_contra! h
    have h2 := Nat.dvd_two_of_totient_le_one (by omega) (by omega : d.totient ≤ 1)
    have := Nat.le_of_dvd (by decide) h2
    omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (2:ℝ) ≤ d.totient)
    (boost_pos ..).le).trans (boost_any _ (by omega))

theorem complementary (h : two ∈ P) (hX : (width P ∅:ℝ) ≤ X) {m k : ℕ}
    (hn : m*k ∈ indices P ∅ (X-width P ∅)) (hk : 1 < k) :
    m ∈ indices (P.erase two) {two} X := by
  obtain ⟨hp,hl⟩ := index_upper (sub_nonneg.mpr hX) hn
  refine index_inner (Nat.pos_of_mul_pos_right hp) ?_
  rw [width_eq h]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_right _ hk'
  rw [← Nat.cast_mul,mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hX))
  have he : boost P (m*k) = boost (P.erase two) (m*k) * boost {two} (m*k) :=
    (congrArg (fun V ↦ boost V (m*k)) (restore_two h).symm).trans (boost_union (omit_two P) _)
  have hb : boost {two} (m*k) ≤ 2 := by
    rw [boost,Finset.prod_singleton]
    unfold two
    split <;> norm_num
  rw [he]
  have hb' := mul_le_mul (boost_mul (P.erase two) m k) hb (boost_pos ..).le
    (mul_pos (boost_pos ..) (boost_pos ..)).le
  refine hb'.trans ?_
  rw [mul_assoc,mul_comm (boost _ k)]
  exact mul_le_mul_of_nonneg_left (twice_boost _ hk) (boost_pos ..).le

end GrowingPeriod.Selected
