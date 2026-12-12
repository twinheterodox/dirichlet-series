module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import FifteenBeta.CertA.Envelope

@[expose] public section
namespace BetaIrr.Fifteen.CertA
open Finset
open BetaIrr.I3.CertA (oddCount oddCount_eq flp flp_neg_succ card_block)

def rr : ℚ := 3/4
def cfun (x y : ℚ) : ℕ := 3 * oddCount (2*y+2*(-(1+rr))*x) (2*y+2*rr*x)

def cp (m p k : ℕ) : ℕ :=
  3 * #{l ∈ Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1)) |
    (p : ℤ) ∣ 2 * (k : ℤ) + 1 + 2 * l}

/-- `P_{p,j}(k) = #{k' ∈ [a_j, b_j], k' ≠ k : p ∣ k' - k}` for the block with `δ_j = d/96`. -/
def Ppj (m p d k : ℕ) : ℕ :=
  #{k' ∈ (Icc ((d * (m + 1) : ℕ) : ℤ) ((nOf m - d * (m + 1) : ℕ) : ℤ)).erase (k : ℤ) |
    (p : ℤ) ∣ k' - k}

lemma cfun_le_cp (m p k : ℕ) (hp : Odd p) : cfun ((nOf m : ℚ) / p) ((k : ℚ) / p) ≤ cp m p k := by
  have hp0 : 0 < p := hp.pos
  have hp' : (0 : ℚ) < ((p : ℤ) : ℚ) := by exact_mod_cast hp0
  have hpZ : Odd (p : ℤ) := by exact_mod_cast hp
  unfold cfun cp
  apply Nat.mul_le_mul_left
  unfold oddCount
  have hu : 2 * ((k : ℚ) / p) + 2 * (-(1 + rr)) * ((nOf m : ℚ) / p) =
      ((2 * (k : ℤ) - 336 * ((m : ℤ) + 1) : ℤ) : ℚ) / ((p : ℤ) : ℚ) := by
    have : (p : ℚ) ≠ 0 := by positivity
    unfold rr nOf; push_cast; field_simp; ring
  have hv : 2 * ((k : ℚ) / p) + 2 * rr * ((nOf m : ℚ) / p) =
      ((2 * (k : ℤ) + 144 * ((m : ℤ) + 1) : ℤ) : ℚ) / ((p : ℤ) : ℚ) := by
    have : (p : ℚ) ≠ 0 := by positivity
    unfold rr nOf; push_cast; field_simp; ring
  rw [hu, hv]
  refine Finset.card_le_card_of_injOn (fun o : ℤ => (o * (p : ℤ) - 2 * (k : ℤ) - 1) / 2) ?_ ?_
  · intro o ho
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc, mem_Icc] at ho ⊢
    obtain ⟨⟨h1, h2⟩, hodd⟩ := ho
    have h1' := Int.floor_lt.1 h1
    have h2' := Int.le_floor.1 h2
    rw [div_lt_iff₀ hp'] at h1'
    rw [le_div_iff₀ hp'] at h2'
    have h1z : 2 * (k : ℤ) - 336 * ((m : ℤ) + 1) < o * p := by exact_mod_cast h1'
    have h2z : o * p ≤ 2 * (k : ℤ) + 144 * ((m : ℤ) + 1) := by exact_mod_cast h2'
    have hw : (o * p) % 2 = 1 := Int.odd_iff.1 (hodd.mul hpZ)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have he : 2 * (k : ℤ) + 1 + 2 * ((o * p - 2 * k - 1) / 2) = o * p := by omega
    rw [he]
    exact Dvd.intro_left o rfl
  · intro o1 ho1 o2 ho2 heq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at ho1 ho2
    have hw1 : (o1 * p) % 2 = 1 := Int.odd_iff.1 (ho1.2.mul hpZ)
    have hw2 : (o2 * p) % 2 = 1 := Int.odd_iff.1 (ho2.2.mul hpZ)
    simp only at heq
    have : o1 * p = o2 * p := by omega
    exact mul_right_cancel₀ (by exact_mod_cast hp0.ne' : (p : ℤ) ≠ 0) this

lemma cp_le (m p k : ℕ) : ((CertA.cp m p k : ℕ) : ℤ) ≤ Arith.cp m p k := by
  unfold CertA.cp Arith.cp
  have e : ((3 * #{l ∈ Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1)) |
      (p : ℤ) ∣ 2 * (k : ℤ) + 1 + 2 * l} : ℕ) : ℤ) =
      ∑ l ∈ Arith.zeroSet m, 3 * (if (p : ℤ) ∣ Arith.wl k l then 1 else 0) := by
    rw [← mul_sum, sum_boole]
    push_cast
    rfl
  rw [e]
  have : (0 : ℤ) ≤ if (p : ℤ) ∣ (nOf m : ℤ) - 2 * k then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma Ppj_eq (m p k : ℕ) (b : ℕ × ℕ) : Arith.Ppj m p k b = CertA.Ppj m p b.1 k := by
  unfold Arith.Ppj CertA.Ppj Arith.blockSet
  refine Finset.card_bij (fun a _ => (a : ℤ)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_erase, mem_Icc] at ha ⊢
    refine ⟨⟨by exact_mod_cast ha.1.1, by exact_mod_cast ha.1.2.1, by exact_mod_cast ha.1.2.2⟩,
      ha.2⟩
  · intro a _ b _ h; exact_mod_cast h
  · intro z hz
    simp only [mem_filter, mem_erase, mem_Icc] at hz
    refine ⟨z.toNat, ?_, by omega⟩
    simp only [mem_filter, mem_erase, mem_Icc]
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]; exact hz.2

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
  let a := b.1 * (m+1)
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

end BetaIrr.Fifteen.CertA
