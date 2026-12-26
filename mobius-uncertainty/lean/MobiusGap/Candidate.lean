module
public import MobiusGap.Tail
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! Realize all local minima for the chosen cutoff with one input whose
support divides a fixed finite product. -/

def winner (ν : AF) (p h : ℕ) : ℕ → ℂ := Classical.choose (least_min ν p h).1

theorem winner_spec (ν : AF) (p h : ℕ) :
    winner ν p h 0 = 1 ∧ localCost ν p h (winner ν p h) = minimum ν p h :=
  Classical.choose_spec (least_min ν p h).1

def vector (ν : AF) (T p j : ℕ) : ℂ :=
  if j = 0 then 1 else if p ≤ T ∧ j ≤ depth T p then winner ν p (depth T p) j else 0

def candidate (ν : AF) (T : ℕ) := assemble (vector ν T)

variable {ν : AF} {p T : ℕ}

theorem candidate_mult (ν : AF) (T : ℕ) : (candidate ν T).IsMultiplicative :=
  assemble_mult _

theorem candidate_eq (ν : AF) (T : ℕ) (hp : p.Prime) :
    powers (candidate ν T) p = vector ν T p :=
  funext fun _ => assemble_pow _ hp (by simp [vector]) _

theorem candidate_min (ν : AF) (hp : p.Prime) (ht : p ≤ T) :
    localCost ν p (depth T p) (powers (candidate ν T) p) = minimum ν p (depth T p) := by
  rw [candidate_eq _ _ hp,← (winner_spec ν p (depth T p)).2]
  apply cost_congr
  intro i hi
  by_cases hz : i = 0
  · rw [hz,(winner_spec ν p _).1]
    simp [vector]
  simp [vector,hz,ht,hi]

theorem candidate_support (ν : AF) (T : ℕ) {n : ℕ} (hn : candidate ν T n ≠ 0) :
    n ∣ ∏ p ∈ (T+1).primesBelow, p ^ depth T p := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn ArithmeticFunction.map_zero
  rw [candidate,assemble_value _ hn',Finsupp.prod_ne_zero_iff] at hn
  have hx (p : ℕ) (hp : p ∈ n.factorization.support) :
      p ≤ T ∧ n.factorization p ≤ depth T p := by
    by_contra h
    exact hn p hp (by simp [vector,Finsupp.mem_support_iff.mp hp,h])
  have hs : n.factorization.support ⊆ (T+1).primesBelow := by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (hx p hp).1,Nat.prime_of_mem_primeFactors hp⟩
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => p ^ depth T p) hs)
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn']
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p (hx p hp).2

theorem candidate_sum (ν : AF) (T : ℕ) : Summable (term (candidate ν T) 1) := by
  let b := ∏ p ∈ (T+1).primesBelow, p ^ depth T p
  have hb : 0 < b := prod_pos fun p hp => pow_pos (Nat.mem_primesBelow.mp hp).2.pos _
  apply summable_of_ne_finset_zero (s := b.divisors)
  intro n hn
  have hz : candidate ν T n = 0 := by
    by_contra h
    exact hn (Nat.mem_divisors.mpr ⟨candidate_support ν T h,hb.ne'⟩)
  simp [term,hz]

end MobiusGap
