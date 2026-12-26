module
public import MobiusGap.Expenses
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {ν g : AF} {T N : ℕ}

def ratios (ν g : AF) (N : ℕ) := ∏ p ∈ N.primesBelow, ratio ν g p

theorem approx_ge (hν : ν.IsMultiplicative) (T : ℕ) : 1 ≤ approxBest ν T := by
  apply one_le_prod₀
  intro p hp
  obtain ⟨h,hp⟩ := Nat.mem_primesBelow.mp hp
  exact minimum_ge hν (depth_ge hp (Nat.le_of_lt_succ h)) p

theorem prod_lower (hν : ν.IsMultiplicative) (hg : g.IsMultiplicative) (hn : T+1 ≤ N) :
    approxBest ν T ≤ ratios ν g N := by
  have hr (p : ℕ) (hp : p.Prime) := ratio_ge hν hg hp
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ (Nat.primesBelow_mono hn)
    (fun _ hp => one_pos.le.trans (hr _ (Nat.mem_primesBelow.mp hp).2))
    (fun _ hp _ => hr _ (Nat.mem_primesBelow.mp hp).2))
  apply prod_le_prod₀
  · intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesBelow.mp hp
    exact one_pos.le.trans (minimum_ge hν (depth_ge hp (Nat.le_of_lt_succ h)) p)
  exact fun _ hp => min_ratio _ hg (Nat.mem_primesBelow.mp hp).2 _

theorem prod_upper (hν : ν.IsMultiplicative) (ht : 0 < T) (hn : T+1 ≤ N) :
    ratios ν (candidate ν T) N ≤ exp (4/(T:ℝ)) * approxBest ν T := by
  let s := (T+1).primesBelow
  let t := N.primesBelow \ s
  let f := ratio ν (candidate ν T)
  have hr (p : ℕ) (hp : p.Prime) : 0 ≤ f p :=
    one_pos.le.trans (ratio_ge hν (candidate_mult _ _) hp)
  have hl : (∏ p ∈ s, f p) ≤ approxBest ν T * exp (2/(T:ℝ)) := by
    have he : exp (2/(T:ℝ)) ≥ ∏ _p ∈ s, exp (2/(T:ℝ)^2) := by
      rw [← exp_sum]
      exact exp_le_exp.mpr (initial_loss ht)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (one_pos.le.trans (approx_ge hν T)))
    rw [approxBest,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ hp => hr _ (Nat.mem_primesBelow.mp hp).2)
      fun _ hp => small_prime hν (Nat.mem_primesBelow.mp hp).2
        (Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1)
  have hr' : (∏ p ∈ t, f p) ≤ exp (2/(T:ℝ)) := by
    refine le_trans ?_ (exp_le_exp.mpr (remaining_loss ht hn))
    rw [exp_sum]
    apply prod_le_prod₀ (fun _ hp => hr _ (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2)
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    have hp := (Nat.mem_primesBelow.mp h).2
    exact large_prime hν hp (lt_of_not_ge fun e => h' (Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le e,hp⟩))
  rw [ratios,← prod_sdiff (Nat.primesBelow_mono hn)]
  refine (mul_le_mul hr' hl (prod_nonneg fun _ hp => hr _ (Nat.mem_primesBelow.mp hp).2)
    (exp_pos _).le).trans_eq ?_
  rw [mul_comm (approxBest _ _),← mul_assoc,← exp_add]
  congr 2
  ring

end MobiusGap
