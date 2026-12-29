module
public import Counts.Impulse
public import Counts.Capacity
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

def largeRows (n W : ℕ) : Prop := ∀ J ∈ queries n, W^2 < row n J

private theorem assemble {n W : ℕ} (hn : 0 < n) (hw : largeRows n W)
    {c : ℕ → ℕ} (hc : allowed c) (S : Finset ((_ : Face) × ℕ)) (hs : S ⊆ requests n c) :
    ∃ M : Family, #M ≤ 32 * #S ∧ (∀ L ∈ M, L ⊆ n.primeFactors ∧ W < row n L) ∧
      ∀ K : Face, #K ≤ 2 → effect M K =
        ∑ r ∈ S, if K = r.1 then -((-1 : ℤ) ^ K.card) else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp [effect]⟩
  | @insert r S hr ih =>
    obtain ⟨hrq, hsq⟩ := insert_subset_iff.mp hs
    obtain ⟨B, hb, hlarge, he⟩ := ih hsq
    obtain ⟨hj, hi⟩ := mem_requests.mp hrq
    obtain ⟨hp, h2⟩ := mem_queries.mp hj
    obtain ⟨Q, hd, hq, huse⟩ := pool hn hp h2
    have hcap := enough hn hc hj (Nat.zero_lt_of_lt hi) hq
      (hb.trans (Nat.mul_le_mul_left _ (card_le_card hsq)))
    obtain ⟨M, hm, hdis, hsub, hdelta⟩ := impulse B Q r.1 hd hcap h2
    refine ⟨M ∪ B, ?_, ?_, fun K hk ↦ ?_⟩
    · rw [card_union_of_disjoint hdis.symm, card_insert_of_notMem hr]
      omega
    · intro L hl
      rcases mem_union.mp hl with hh | hh
      · obtain ⟨hL, hrow⟩ := huse L (hsub L hh)
        exact ⟨hL, lt_of_not_ge fun h ↦
          (not_le.mpr (hw _ hj)) (hrow.trans (Nat.pow_le_pow_left h 2))⟩
      · exact hlarge L hh
    · rw [effect_union hdis.symm, hdelta _ hk, he _ hk, sum_insert hr]

/-- Flip only divisors larger than W, prescribing every depth-two row simultaneously. -/
theorem interpolate {n W : ℕ} (hn : 0 < n) (hw : largeRows n W)
    {c : ℕ → ℕ} (hc : allowed c) :
    ∃ M : Family, (∀ L ∈ M, L ⊆ n.primeFactors ∧ W < row n L) ∧
      ∀ K ∈ queries n, effect M K = -((-1 : ℤ) ^ K.card) * c (row n K) := by
  obtain ⟨M, _, hM, he⟩ := assemble hn hw hc _ (Subset.refl _)
  refine ⟨M, hM, fun K hk ↦ ?_⟩
  rw [he _ (mem_queries.mp hk).2, requests, sum_sigma, sum_eq_single_of_mem K hk]
  · simp [mul_comm]
  · intro J _ hj
    simp [Ne.symm hj]

end Counts
