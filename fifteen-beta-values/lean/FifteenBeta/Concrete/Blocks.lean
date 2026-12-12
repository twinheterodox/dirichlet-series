module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import FifteenBeta.Concrete.Data
public import BetaIrrational.I3.Concrete.Blocks

@[expose] public section


namespace BetaIrr.Fifteen

open Finset
open BetaIrr.I3 (prod_list_blocks sum_list_blocks list_sum_ite_le)
open scoped BigOperators

/-- The index interval of block `b = (k, m_j)`: `[k(m+1), n - k(m+1)]`. -/
def blk (m : ℕ) (b : ℕ × ℕ) : Finset ℕ := Icc (b.1 * (m + 1)) (nOf m - b.1 * (m + 1))

lemma Bk_eq (m k : ℕ) : Bk m k = (blocks.map (fun b => if k ∈ blk m b then b.2 else 0)).sum := by
  simp only [Bk, blk, Finset.mem_Icc]

lemma blocks_fst_le : ∀ b ∈ blocks, b.1 ≤ 30 := by decide

lemma blk_subset (m : ℕ) : ∀ b ∈ blocks, blk m b ⊆ range (nOf m + 1) := by
  intro b _ k hk
  simp only [blk, Finset.mem_Icc] at hk
  simp only [Finset.mem_range]
  omega

/-- The block product equals `Π_{k ≤ n} x_k^{B_k}`. -/
lemma prod_blocks {M : Type*} [CommMonoid M] (m : ℕ) (x : ℕ → M) :
    (blocks.map (fun b => (∏ k ∈ blk m b, x k) ^ b.2)).prod
      = ∏ k ∈ range (nOf m + 1), x k ^ Bk m k := by
  rw [prod_list_blocks x (blk m) _ blocks (blk_subset m)]
  simp only [Bk_eq]

/-- `B_k ≤ S = 31`. -/
lemma Bk_le (m k : ℕ) : Bk m k ≤ 31 := by
  rw [Bk, ← S_eq]
  exact list_sum_ite_le blocks _

/-- `B_k ≥ 1` for `k ≤ n` (the `δ = 0` block covers everything). -/
lemma Bk_ge (m k : ℕ) (hk : k ≤ nOf m) : 1 ≤ Bk m k := by
  rw [Bk, show blocks = (0, 1) :: blocks.tail from rfl, List.map_cons, List.sum_cons]
  have : (if (0, 1).1 * (m + 1) ≤ k ∧ k ≤ nOf m - (0, 1).1 * (m + 1) then (0, 1).2
      else 0) = 1 := by simp [hk]
  omega

/-- Mirror symmetry of the block counts: `B_{n-k} = B_k`. -/
lemma Bk_mirror (m k : ℕ) (hk : k ≤ nOf m) : Bk m (nOf m - k) = Bk m k := by
  rw [Bk_eq, Bk_eq]
  congr 1
  refine List.map_congr_left (fun b hb => ?_)
  have h46 := blocks_fst_le b hb
  have hn : nOf m = 96 * (m + 1) := rfl
  have hiff : nOf m - k ∈ blk m b ↔ k ∈ blk m b := by
    have hq : b.1 * (m + 1) ≤ nOf m := by rw [hn]; nlinarith
    simp only [blk, Finset.mem_Icc]
    generalize b.1 * (m + 1) = q at *
    omega
  simp only [hiff]

/-- `Σ_{k ≤ n} B_k = 2046(m+1) + 31`. -/
lemma sum_Bk (m : ℕ) : ∑ k ∈ range (nOf m + 1), Bk m k = 2046 * (m + 1) + 31 := by
  simp only [Bk_eq]
  rw [sum_list_blocks (blk m) _ blocks (blk_subset m)]
  simp only [blocks, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.card_Icc,
    nOf]
  omega

end BetaIrr.Fifteen
