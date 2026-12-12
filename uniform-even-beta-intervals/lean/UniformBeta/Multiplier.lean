module

public import UniformBeta.Power

@[expose] public section
noncomputable section
namespace UniformBeta
open FifteenBeta (aPow a_isolated a_bound_sharp_pow grouped_repeated inverse_bound)
open Finset BetaIrr BetaIrr.Fifteen BetaIrr.Arith BetaIrr.Fifteen.Arith
open BetaIrr.PFData (Bq)
open PoweredBeta (order piece correction grouped)
open BetaIrr.I3.Arith (vge_two_pow padicValRat_int_le)
variable {p q : ℕ} [hp : Fact p.Prime]

def weight (m q r k : ℕ) (j : Fin (31*q)) : ℚ :=
  aPow m q (31*q-j.val) k * (((order (2*r+1) j - 1).choose (2*r) : ℕ) : ℚ)

theorem weight_large (m q r : ℕ) (hp2 : p ≠ 2) (hpn : nOf m < p)
    (k : ℕ) (hk : k ≤ nOf m) (j : Fin (31*q)) :
    vge p 0 (weight m q r k j) := by
  unfold weight
  exact vge_mul (a_isolated m q hp2 _ k hk (by unfold repeats; omega)) (vge_nat _)

theorem weight_bounds (m q r : ℕ) (hrq : q ≤ r) (hn : ¬ (p ≠ 2 ∧ nOf m < p))
    (hs : ¬ (p ≠ 2 ∧ NN m < p^2))
    (k : ℕ) (hk : k ≤ nOf m) (j : Fin (31*q)) :
    vge p (-(q:ℤ)*Ep m p - loss m q r p) (weight m q r k j * 2^order (2*r+1) j) ∧
    vge p (-(q:ℤ)*Ep m p - loss m q r p) (weight m q r k j * 2^order (2*r+1) j * Bq (order (2*r+1) j) k) := by
  let i := 31*q-j.val
  have h : vge p (-(q:ℤ)*Ep m p - loss m q r p) (aPow m q i k * 2^(i+2*r)) ∧
      vge p (-(q:ℤ)*Ep m p - loss m q r p) (aPow m q i k * 2^(i+2*r) * Bq (i+2*r) k) := by
    unfold Ep
    by_cases h2 : p = 2
    · subst p
      have h := bounds_two_pow m q r i k hrq hk
      have hl := loss_nonneg m q r 2
      simp only [ite_true]
      exact ⟨vge_mono h.1 (by omega), vge_mono h.2 (by omega)⟩
    have hpn : ¬ nOf m < p := fun ht ↦ hn ⟨h2,ht⟩
    simp only [h2,hpn,ite_false]
    split_ifs with hN
    · exact False.elim (hs ⟨h2,hN⟩)
    · exact bounds_small_pow m q r hrq (le_of_not_gt hpn) h2 i k hk
  unfold weight
  rw [mul_right_comm, show order (2*r+1) j = i+2*r by rfl, mul_right_comm _ _ (Bq _ _)]
  exact ⟨by simpa only [add_zero] using vge_mul h.1 (vge_nat ((i+2*r-1).choose (2*r))),
         by simpa only [add_zero] using vge_mul h.2 (vge_nat ((i+2*r-1).choose (2*r)))⟩

theorem repeated_weight (m q r : ℕ) (hrq : q ≤ r) (hpn : p ≤ nOf m) (hp2 : p ≠ 2) (hN : NN m < p^2)
    (k : ℕ) (hk : k ≤ nOf m) (hr : repeats (nOf m) p k) (j : Fin (31*q)) :
    vge p (-(q:ℤ)*Esharp m p - loss m q r p + order (2*r+1) j) (weight m q r k j) := by
  let i := 31*q-j.val
  have hA := a_bound_sharp_pow m q hp2 hN i k hk
  have he := mul_le_mul_of_nonneg_left (sharp_le m p k hk hr) (Int.natCast_nonneg q)
  unfold weight
  refine vge_mono (vge_mul hA (vge_nat _)) ?_
  rw [show order (2*r+1) j = i+2*r from rfl]
  have hL := loss_ge m q r p hpn
  rw [Nat.cast_sub (by omega : 2*q ≤ 2*r)] at hL
  push_cast at hL ⊢
  linarith

theorem sharp_weight (m q r : ℕ) (hrq : q ≤ r) (hpn : p ≤ nOf m) (hp2 : p ≠ 2) (hN : NN m < p^2)
    (k : ℕ) (hk : k ≤ nOf m) (j : Fin (31*q)) :
    vge p (-(q:ℤ)*Esharp m p - loss m q r p) (weight m q r k j) := by
  by_cases hr : repeats (nOf m) p k
  · exact vge_mono (repeated_weight m q r hrq hpn hp2 hN k hk hr j) (by omega)
  have hh : 0 ≤ Esharp m p := le_max_left _ _
  have ht := a_isolated m q hp2 (31*q-j.val) k hk hr
  unfold weight
  exact vge_mono (vge_mul ht (vge_nat _))
    (by
      rw [neg_mul, add_zero]
      exact sub_nonpos.mpr ((neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) hh)).trans (loss_nonneg ..)))

theorem sharp_correction (m q r : ℕ) (hrq : q ≤ r) (hpn : p ≤ nOf m) (hp2 : p ≠ 2) (hN : NN m < p^2)
    (hz : ∀ l ∈ Icc 1 (nOf m), ∑ k ∈ range (nOf m+1), piece (weight m q r) (order (2*r+1)) l k = 0) :
    vge p (-(q:ℤ)*Esharp m p - loss m q r p) (correction (nOf m) (weight m q r) (order (2*r+1))) := by
  refine grouped_repeated _ _ hp2 (sharp_weight m q r hrq hpn hp2 hN) ?_ hz
  intro l hl k hk hr
  refine vge_sum _ _ (fun j _ ↦ ?_)
  simpa only [add_neg_cancel_right] using vge_mul (repeated_weight m q r hrq hpn hp2 hN k hk hr j)
    (inverse_bound m hp2 hN l hl k hk (order (2*r+1) j))

theorem clear_cost (m q r : ℕ) (x : ℚ) (h : ∀ p : ℕ, p.Prime → vge p (-(q:ℤ)*Ep m p - loss m q r p) x) :
    ∃ z : ℤ, (z:ℚ) = (D m ^ q * (extra m : ℚ)^(2*r-2*q)) * x := by
  refine int_of_forall_vge (fun p hp ↦ ?_)
  let : Fact p.Prime := ⟨hp⟩
  have hd : vge p (Ep m p) (D m) := fun _ ↦ (padicValRat_D m p).ge
  refine vge_mono (vge_mul (vge_mul (vge_pow hd q) (cost_paid m q r p)) (h p hp)) ?_
  exact le_of_eq (by ring)

theorem clear_weight (m q r : ℕ) (hrq : q ≤ r) (k : ℕ) (hk : k ≤ nOf m) (j : Fin (31*q)) :
    ∃ z : ℤ, (z:ℚ) = (D m ^ q * (extra m : ℚ)^(2*r-2*q)) * (weight m q r k j * 2^order (2*r+1) j) := by
  refine clear_cost m q r _ fun p hp ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  by_cases hn : p ≠ 2 ∧ nOf m < p
  · rw [Ep_eq_zero_of_lt hn.1 hn.2, mul_zero,loss,ite_eq_right (not_le.mpr hn.2),sub_zero]
    exact vge_mul (weight_large m q r hn.1 hn.2 k hk j) (vge_two_pow _)
  by_cases hs : p ≠ 2 ∧ NN m < p^2
  · rw [Ep, ite_eq_right hs.1, ite_eq_right (fun h ↦ hn ⟨hs.1,h⟩), ite_eq_left hs.2]
    simpa only [add_zero] using vge_mul (sharp_weight m q r hrq (le_of_not_gt (fun h ↦ hn ⟨hs.1,h⟩)) hs.1 hs.2 k hk j) (vge_two_pow _)
  exact (weight_bounds m q r hrq hn hs k hk j).1

theorem clear_correction (m q r : ℕ) (hrq : q ≤ r)
    (hz : ∀ l ∈ Icc 1 (nOf m), ∑ k ∈ range (nOf m+1), piece (weight m q r) (order (2*r+1)) l k = 0) :
    ∃ z : ℤ, (z:ℚ) = (D m ^ q * (extra m : ℚ)^(2*r-2*q)) * correction (nOf m) (weight m q r) (order (2*r+1)) := by
  refine clear_cost m q r _ fun p hp ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  by_cases hn : p ≠ 2 ∧ nOf m < p
  · rw [Ep_eq_zero_of_lt hn.1 hn.2, mul_zero,loss,ite_eq_right (not_le.mpr hn.2),sub_zero]
    exact grouped _ _ hn.1 hn.2 (weight_large m q r hn.1 hn.2) hz
  by_cases hs : p ≠ 2 ∧ NN m < p^2
  · rw [Ep, ite_eq_right hs.1, ite_eq_right (fun h ↦ hn ⟨hs.1,h⟩), ite_eq_left hs.2]
    exact sharp_correction m q r hrq (le_of_not_gt (fun h ↦ hn ⟨hs.1,h⟩)) hs.1 hs.2 hz
  refine vge_neg (vge_sum _ _ fun k hk ↦ vge_sum _ _ fun j _ ↦ ?_)
  rw [mul_assoc]
  simpa only [zero_add] using vge_mul (vge_neg_one_pow (p := p) k)
    (weight_bounds m q r hrq hn hs k (Nat.lt_succ_iff.mp (mem_range.mp hk)) j).2

end UniformBeta
