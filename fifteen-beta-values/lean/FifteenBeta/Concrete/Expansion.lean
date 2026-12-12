module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import BetaIrrational.Concrete.PartialFrac
public import FifteenBeta.Concrete.Blocks

@[expose] public section


set_option maxRecDepth 8192

namespace BetaIrr.Fifteen

open BetaIrr.I3 (prod_list_blocks)
open Polynomial Finset Filter Topology
open scoped BigOperators

/-- The zero run `[-168(m+1)-1, 72(m+1)]` (multiplicity 3). -/
def Zset (m : ℕ) : Finset ℤ := Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1))

lemma card_Zset (m : ℕ) : (Zset m).card = 240 * (m + 1) + 2 := by
  rw [Zset, Int.card_Icc]
  omega

/-- The numerator `(2t + n + 1) Π_l (t - l)^3`. -/
noncomputable def Npoly (m : ℕ) : ℚ[X] :=
  (C 2 * X + C ((nOf m : ℚ) + 1)) * ∏ l ∈ Zset m, (X - C (l : ℚ)) ^ 3

/-- The pole centres `-k - 1/2`. -/
def cen (k : ℕ) : ℚ := -(k : ℚ) - 1 / 2

/-- The denominator `Π_{k ≤ n} (t + k + 1/2)^{B_k}`. -/
noncomputable def Dpoly (m : ℕ) : ℚ[X] := PF.den (range (nOf m + 1)) cen (Bk m)

lemma cen_injOn (s : Set ℕ) : Set.InjOn cen s := fun a _ b _ h => by
  simp only [cen, sub_left_inj, neg_inj, Nat.cast_inj] at h
  exact h

lemma natDegree_Npoly_le (m : ℕ) : (Npoly m).natDegree ≤ 1 + 3 * (240 * (m + 1) + 2) := by
  unfold Npoly
  refine (natDegree_mul_le).trans (add_le_add natDegree_linear_le ?_)
  refine (natDegree_prod_le _ _).trans ?_
  rw [← card_Zset, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun l _ => natDegree_pow_le.trans ?_)
  rw [natDegree_X_sub_C]

lemma natDegree_Npoly_lt (m : ℕ) : (Npoly m).natDegree < ∑ k ∈ range (nOf m + 1), Bk m k := by
  rw [sum_Bk]
  have := natDegree_Npoly_le m
  omega

lemma aeval_Dpoly (m : ℕ) (t : ℝ) :
    aeval t (Dpoly m) = (blocks.map (fun b =>
      (∏ k ∈ Icc (b.1 * (m + 1)) (nOf m - b.1 * (m + 1)),
        (t + (k : ℝ) + 1 / 2)) ^ b.2)).prod := by
  change _ = (blocks.map (fun b => (∏ k ∈ blk m b, (t + (k : ℝ) + 1 / 2)) ^ b.2)).prod
  rw [prod_blocks, Dpoly, PF.den, map_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp only [map_pow, map_sub, aeval_X, aeval_C, eq_ratCast, cen]
  push_cast
  ring

lemma aeval_Npoly (m : ℕ) (t : ℝ) :
    aeval t (Npoly m) = (2 * t + (nOf m : ℝ) + 1) *
      ∏ l ∈ Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1)), (t - (l : ℝ)) ^ 3 := by
  simp only [Npoly, Zset, map_mul, map_add, map_prod, map_pow, map_sub, aeval_X, aeval_C,
    eq_ratCast]
  push_cast
  ring

/-- `R m = N / D` everywhere (both sides are `0` at the poles). -/
lemma R_eq_ratfun (m : ℕ) (t : ℝ) : R m t = aeval t (Npoly m) / aeval t (Dpoly m) := by
  rw [R, aeval_Npoly, aeval_Dpoly]

lemma R_eq_ratfun' (m : ℕ) : R m = fun t => aeval t (Npoly m) / aeval t (Dpoly m) :=
  funext (R_eq_ratfun m)

/-! ### The power series side -/

lemma shiftPS_cof (m k : ℕ) :
    PF.shiftPS (cen k) (PF.cof (range (nOf m + 1)) cen (Bk m) k)
      = ∏ k' ∈ (range (nOf m + 1)).erase k,
          (PowerSeries.C ((k' : ℚ) - k) + PowerSeries.X) ^ Bk m k' := by
  unfold PF.cof
  rw [map_prod]
  refine Finset.prod_congr rfl (fun k' _ => ?_)
  rw [map_pow, PF.shiftPS_X_sub_C]
  congr 3
  simp only [cen]
  ring

lemma denSeries_eq (m k : ℕ) :
    denSeries m k = ∏ k' ∈ (range (nOf m + 1)).erase k,
      (PowerSeries.C ((k' : ℚ) - k) + PowerSeries.X)⁻¹ ^ Bk m k' := by
  change (blocks.map (fun b =>
    (∏ k' ∈ (blk m b).erase k, (PowerSeries.C ((k' : ℚ) - k) + PowerSeries.X)⁻¹) ^ b.2)).prod = _
  rw [prod_list_blocks _ (fun b => (blk m b).erase k) ((range (nOf m + 1)).erase k) blocks
    (fun b hb => Finset.erase_subset_erase k (blk_subset m b hb))]
  refine Finset.prod_congr rfl (fun k' hk' => ?_)
  have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
  rw [Bk_eq]
  congr 2
  refine List.map_congr_left (fun b _ => ?_)
  simp [Finset.mem_erase, hne]

lemma denSeries_mul (m k : ℕ) :
    denSeries m k * PF.shiftPS (cen k) (PF.cof (range (nOf m + 1)) cen (Bk m) k) = 1 := by
  rw [denSeries_eq, shiftPS_cof, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun k' hk' => ?_)
  have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
  rw [← mul_pow, PowerSeries.inv_mul_cancel, one_pow]
  simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  rw [sub_ne_zero]
  exact_mod_cast hne

lemma numSeries_eq (m k : ℕ) : numSeries m k = PF.shiftPS (cen k) (Npoly m) := by
  unfold numSeries Npoly
  rw [map_mul, map_prod]
  congr 1
  · rw [map_add, map_mul, PF.shiftPS_C, PF.shiftPS_X, PF.shiftPS_C,
      show (nOf m : ℚ) - 2 * k = 2 * cen k + ((nOf m : ℚ) + 1) by simp only [cen]; ring,
      map_add, map_mul, map_ofNat]
    ring
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [map_pow, PF.shiftPS_X_sub_C]
    simp only [cen]

lemma fSeries_eq (m k : ℕ) : fSeries m k = PF.shiftPS (cen k) (Npoly m) * denSeries m k := by
  rw [fSeries, numSeries_eq]

end BetaIrr.Fifteen
