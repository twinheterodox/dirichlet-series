module
public import MobiusGap.Pointwise
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {T N : ℕ}

theorem initial_loss (ht : 0 < T) :
    (∑ _p ∈ (T+1).primesBelow, 2/(T:ℝ)^2) ≤ 2/(T:ℝ) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hs : (T+1).primesBelow ⊆ Icc 1 T := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesBelow.mp hp
    exact mem_Icc.mpr ⟨hp'.pos,Nat.le_of_lt_succ hp⟩
  have hc : ((T+1).primesBelow.card : ℝ) ≤ T := by
    exact_mod_cast (show (T+1).primesBelow.card ≤ T by simpa using card_le_card hs)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2/(T:ℝ)^2)) ?_
  exact le_of_eq (by field_simp)

theorem remaining_loss (ht : 0 < T) (hn : T+1 ≤ N) :
    (∑ p ∈ N.primesBelow \ (T+1).primesBelow, 2/(p:ℝ)^2) ≤ 2/(T:ℝ) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hs : N.primesBelow \ (T+1).primesBelow ⊆ Ico (T+1) N := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hp
    exact mem_Ico.mpr ⟨le_of_not_gt fun h => hp' (Nat.mem_primesBelow.mpr ⟨h,hp⟩),hl⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 2/(n:ℝ)^2) hs
    (fun _ _ _ => by positivity)) ?_
  have h (k : ℕ) (hk : T ≤ k) :
      (∑ p ∈ Ico (T+1) (k+1), 2/(p:ℝ)^2) ≤ 2/(T:ℝ) - 2/(k:ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top (Nat.succ_le_succ hk),Nat.cast_add,Nat.cast_one]
      have hp : (0:ℝ) < k := by exact_mod_cast ht.trans_le hk
      have hh : 2/((k:ℝ)+1)^2 ≤ 2/(k:ℝ) - 2/(k+1:ℝ) := by
        field_simp
        linarith
      change (∑ p ∈ Ico (T+1) (k+1), 2/(p:ℝ)^2) + 2/(↑(k+1):ℝ)^2 ≤ _
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih,hh]
  obtain _|k := N
  · omega
  exact (h k (by omega)).trans (sub_le_self _ (by positivity))

end MobiusGap
