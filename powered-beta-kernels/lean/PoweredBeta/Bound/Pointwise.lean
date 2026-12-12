module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import PoweredBeta.Bound.Envelope

@[expose] public section
namespace BetaIrr.I3.Bound
open Finset
open BetaIrr.I3.CertA (cfun cfun_le_cp rr oddCount_eq flp flp_neg_succ card_block Ppj)

lemma C_le (m p k : ℕ) (hp : Odd p) :
    3 * C (nOf m / (p:ℚ)) (k / (p:ℚ)) ≤ Arith.cp m p k := by
  refine le_trans ?_ (cp_le m p k)
  have he (x y : ℚ) (hx : 0 ≤ x) : 3 * C x y = (cfun x y : ℤ) := by
    unfold cfun C
    rw [Nat.cast_mul, Nat.cast_ofNat, oddCount_eq _ _ (by unfold rr; linarith)]
    congr 2 <;> unfold offset rr <;> norm_num <;> ring_nf
  rw [he _ _ (by positivity)]
  exact_mod_cast cfun_le_cp m p k hp

lemma block_eq (m p k : ℕ) (hp : 0 < p) (b : ℕ × ℕ) (hb : b ∈ blocks) :
    N (nOf m / (p:ℚ)) (k / (p:ℚ)) b =
      (if k ∈ blk m b then (1:ℤ) else 0) + Arith.Ppj m p k b := by
  let a := 3 * b.1 * (m+1)
  let z := nOf m - a
  have ha : 2 * a ≤ nOf m := by
    have := blocks_fst_le b hb
    unfold a nOf; nlinarith
  have h1 : (k:ℚ)/p - offset (left b) (nOf m / (p:ℚ)) =
      (((k:ℤ)-a:ℤ):ℚ) / (p:ℤ) := by unfold left offset a nOf; push_cast; ring
  have h2 : offset (right b) (nOf m / (p:ℚ)) - k / (p:ℚ) =
      (((z:ℤ)-k:ℤ):ℚ) / (p:ℤ) := by
    unfold right offset z
    rw [Nat.cast_sub (by omega : a ≤ nOf m)]
    unfold a nOf; push_cast; ring
  rw [N,h1,h2,Ppj_eq,Ppj]
  have h := card_block hp (a:ℤ) z k (by unfold z; omega)
  rw [show (a:ℤ)-1-k = -((k:ℤ)-a)-1 by ring,flp_neg_succ hp] at h
  have he : (k ∈ blk m b) ↔ ((a:ℤ) ≤ k ∧ (k:ℤ) ≤ z) := by
    unfold blk; rw [mem_Icc]; unfold z a; omega
  rw [h]
  simp only [he]
  unfold flp
  omega

lemma sharp_at (m p k : ℕ) (hp : Odd p) :
    (Bk m k : ℤ) + 2 - Arith.eSharp m p k ≤ f (nOf m / (p:ℚ)) (k / (p:ℚ)) := by
  have hb : (Bk m k : ℤ) = (blocks.map fun b =>
      (b.2 : ℤ) * (if k ∈ blk m b then (1:ℤ) else 0)).sum := by
    rw [Bk_eq, Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b _ ↦ ?_)
    simp [Function.comp_apply, mul_ite]
  unfold f
  rw [List.map_congr_left (l := blocks) (fun b hb ↦
    show (b.2:ℤ) * N (nOf m / (p:ℚ)) (k / (p:ℚ)) b = _ by
      rw [block_eq m p k hp.pos b hb,mul_add])]
  rw [List.sum_map_add, ← hb, Arith.eSharp_eq]
  linarith [C_le m p k hp]

end BetaIrr.I3.Bound
