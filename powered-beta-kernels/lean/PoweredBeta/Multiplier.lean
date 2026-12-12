module

public import PoweredBeta.Grouping
public import PoweredBeta.Criterion

@[expose] public section
noncomputable section
namespace PoweredBeta
open Finset BetaIrr BetaIrr.I3 BetaIrr.Arith BetaIrr.I3.Arith
open BetaIrr.PFData (Bq)
variable {p q : ℕ} [hp : Fact p.Prime]

def weight (m q k : ℕ) (j : Fin (35*q)) : ℚ :=
  aPow m q (35*q-j.val) k * (((order (2*q+1) j - 1).choose (2*q) : ℕ) : ℚ)

theorem weight_large (m q : ℕ) (hp2 : p ≠ 2) (hpn : nOf m < p)
    (k : ℕ) (hk : k ≤ nOf m) (j : Fin (35*q)) :
    vge p 0 (weight m q k j) := by
  unfold weight
  exact vge_mul (a_int_pow m q hp2 hpn _ k hk) (vge_nat _)

theorem weight_bounds (m q : ℕ) (hn : ¬ (p ≠ 2 ∧ nOf m < p))
    (k : ℕ) (hk : k ≤ nOf m) (j : Fin (35*q)) :
    vge p (-(q:ℤ)*Ep m p) (weight m q k j * 2^order (2*q+1) j) ∧
    vge p (-(q:ℤ)*Ep m p) (weight m q k j * 2^order (2*q+1) j * Bq (order (2*q+1) j) k) := by
  let i := 35*q-j.val
  have h : vge p (-(q:ℤ)*Ep m p) (aPow m q i k * 2^(i+2*q)) ∧
      vge p (-(q:ℤ)*Ep m p) (aPow m q i k * 2^(i+2*q) * Bq (i+2*q) k) := by
    unfold Ep
    by_cases h2 : p = 2
    · subst h2; simpa using bounds_two_pow m q i k hk
    have hpn : ¬ nOf m < p := fun ht ↦ hn ⟨h2,ht⟩
    simp only [h2,hpn,ite_false]
    split_ifs with hN
    · exact bounds_sharp_pow m q h2 hN i k hk
    · exact bounds_small_pow m q h2 i k hk
  unfold weight
  rw [mul_right_comm, show order (2*q+1) j = i+2*q by rfl, mul_right_comm _ _ (Bq _ _)]
  exact ⟨by simpa only [add_zero] using vge_mul h.1 (vge_nat ((i+2*q-1).choose (2*q))),
         by simpa only [add_zero] using vge_mul h.2 (vge_nat ((i+2*q-1).choose (2*q)))⟩

theorem clear_cost (m q : ℕ) (x : ℚ) (h : ∀ p : ℕ, p.Prime → vge p (-(q:ℤ)*Ep m p) x) :
    ∃ z : ℤ, (z:ℚ) = D m ^ q * x := by
  refine int_of_forall_vge (fun p hp ↦ ?_)
  let : Fact p.Prime := ⟨hp⟩
  have hd : vge p (Ep m p) (D m) := fun _ ↦ (padicValRat_D m p).ge
  simpa only [neg_mul, add_neg_cancel] using vge_mul (vge_pow hd q) (h p hp)

theorem clear_weight (m q : ℕ) (k : ℕ) (hk : k ≤ nOf m) (j : Fin (35*q)) :
    ∃ z : ℤ, (z:ℚ) = D m ^ q * (weight m q k j * 2^order (2*q+1) j) := by
  refine clear_cost m q _ fun p hp ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  by_cases hn : p ≠ 2 ∧ nOf m < p
  · rw [Ep_eq_zero_of_lt hn.1 hn.2, mul_zero]
    exact vge_mul (weight_large m q hn.1 hn.2 k hk j) (vge_two_pow _)
  exact (weight_bounds m q hn k hk j).1

theorem clear_correction (m q : ℕ)
    (hz : ∀ l ∈ Icc 1 (nOf m), ∑ k ∈ range (nOf m+1), piece (weight m q) (order (2*q+1)) l k = 0) :
    ∃ z : ℤ, (z:ℚ) = D m ^ q * correction (nOf m) (weight m q) (order (2*q+1)) := by
  refine clear_cost m q _ fun p hp ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  by_cases hn : p ≠ 2 ∧ nOf m < p
  · rw [Ep_eq_zero_of_lt hn.1 hn.2, mul_zero]
    exact grouped _ _ hn.1 hn.2 (weight_large m q hn.1 hn.2) hz
  refine vge_neg (vge_sum _ _ fun k hk ↦ vge_sum _ _ fun j _ ↦ ?_)
  rw [mul_assoc]
  simpa only [zero_add] using vge_mul (vge_neg_one_pow (p := p) k)
    (weight_bounds m q hn k (Nat.lt_succ_iff.mp (mem_range.mp hk)) j).2

end PoweredBeta
