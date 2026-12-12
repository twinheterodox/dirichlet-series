module

public import GrowingPeriod.Selected
public import GrowingPeriod.Pairs
public import GrowingPeriod.HalfCharge

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset

def halfSet (r : Bool) (S : Finset ℕ) := S.biUnion (fun m ↦ halfRow r (5*m))

def expense (S : Finset ℕ) := ∏ m ∈ S, halfCharge (5*m)

def weight (S : Finset ℕ) := ∑ m ∈ S, ((5*m).totient:ℝ)/2

variable {S : Finset ℕ}

theorem expense_pos (hS : ∀ m ∈ S, 0 < m) : 0 < expense S :=
  prod_pos fun m h ↦ halfCharge_pos (Nat.mul_pos (by decide) (hS m h))

theorem half_disjoint (r : Bool) (S : Finset ℕ) :
    (S:Set ℕ).PairwiseDisjoint (fun m ↦ halfRow r (5*m)) := by
  intro n _ m _ h
  exact disjoint_left.mpr fun t ht hu ↦
    h (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
      ((row_den (half_row ht)).symm.trans (row_den (half_row hu))))

theorem half_weight (r : Bool) (hS : ∀ m ∈ S, 0 < m) :
    ((halfSet r S).card:ℝ) ≤ weight S := by
  rw [halfSet,card_biUnion (half_disjoint ..),Nat.cast_sum,weight]
  refine sum_le_sum fun m hm ↦ ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
    (half_card r (dvd_mul_right 5 m) (Nat.mul_pos (by decide) (hS m hm)))

def halves (r : Bool) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) : Selection where
  T := halfSet r S
  A := expense S
  apos := expense_pos hS
  paid n := by
    rw [halfSet,prod_biUnion (half_disjoint ..),expense,← prod_pow]
    apply prod_dvd_prod_of_dvd
    intro m hm
    have he : ∏ t ∈ halfRow r (5*m), payment n t.den =
        ∏ _t ∈ halfRow r (5*m), payment n (5*m) :=
      prod_congr rfl fun _ h ↦ by rw [row_den (half_row h)]
    rw [he,prod_const]
    exact covers n _ (half_card r (dvd_mul_right 5 m) (Nat.mul_pos (by decide) (hS m hm)))
  pos t ht := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp ht
    exact half_pos h
  reflect t ht := by
    obtain ⟨m,hm,h⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨m,hm,half_reflect (dvd_mul_right ..) h⟩

def join (U V : Selection) : Selection where
  T := U.T ∪ V.T
  A := U.A * V.A
  apos := Nat.mul_pos U.apos V.apos
  paid n := by
    rw [mul_pow]
    refine dvd_trans ?_ (mul_dvd_mul (U.paid n) (V.paid n))
    rw [← prod_union_inter]
    exact dvd_mul_right ..
  pos t ht := (mem_union.mp ht).elim (U.pos t) (V.pos t)
  reflect t ht := mem_union.mpr ((mem_union.mp ht).imp (U.reflect t) (V.reflect t))

end GrowingPeriod.Selected
