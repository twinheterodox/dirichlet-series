module

public import EvenBeta.Lcm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

/-! At fixed integration depth, the ordinary LCM growth contributes one
term for each reciprocal in the harmonic number. -/

namespace EvenBeta

open Filter Chebyshev
open Nat (lcmUpto lcmUpto_ne_zero)
open scoped Topology

private theorem tendsto_nat_div (j : ℕ) (hj : j ≠ 0) :
    Tendsto (fun k : ℕ ↦ k / j) atTop atTop := by
  have hp : (0 : ℝ) < (j : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hj)
  simpa only [mul_comm ((j : ℝ)⁻¹), ← div_eq_mul_inv, Nat.floor_div_natCast,
    Nat.floor_natCast] using tendsto_nat_floor_mul_atTop ((j : ℝ)⁻¹) hp

private theorem tendsto_cast_nat_div_div (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k / j : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (j : ℝ)⁻¹) := by
  have ht := (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr (Nat.cast_nonneg j))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, mul_comm ((j : ℝ)⁻¹), ← div_eq_mul_inv,
    Nat.floor_div_natCast, Nat.floor_natCast] using ht

private theorem tendsto_log_lcmUpto_div (j : ℕ) (hj : j ≠ 0) :
    Tendsto (fun k : ℕ ↦ Real.log (lcmUpto (k / j) : ℝ) / (k : ℝ))
      atTop (𝓝 (j : ℝ)⁻¹) := by
  have hj' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_nat_div j hj)
  have ht := (Chebyshev.tendsto_psi_div_atTop.comp hj').mul (tendsto_cast_nat_div_div j)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nat_div j hj).eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, psi_eq_log_lcmUpto]
  have hq : ((k / j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_mul_div_comm, mul_comm ((k / j : ℕ) : ℝ), mul_div_mul_right _ _ hq]

private theorem sum_inv_Icc_eq_harmonic (d : ℕ) :
    (∑ j ∈ Finset.Icc 1 d, (j : ℝ)⁻¹) = (harmonic d : ℝ) := by
  have hs : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hs, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, harmonic, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [add_comm]

/-- The denominator growth formula in Section 4, for fixed depth. -/
theorem tendsto_log_scaledDelta_div (d : ℕ) :
    Tendsto (fun k : ℕ ↦ Real.log (scaledDelta d k : ℝ) / (k : ℝ)) atTop
      (𝓝 (Real.log 4 + (harmonic d : ℝ))) := by
  have ht := tendsto_finsetSum (Finset.Icc 1 d) (fun j hj ↦
    tendsto_log_lcmUpto_div j (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))
  rw [sum_inv_Icc_eq_harmonic d] at ht
  apply (ht.const_add (Real.log 4)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnonzero (j : ℕ) : (lcmUpto (k / j) : ℝ) ≠ 0 := by
    exact_mod_cast lcmUpto_ne_zero (k / j)
  unfold scaledDelta
  rw [delta_eq_prod_lcm, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Real.log_mul,
    Real.log_pow, Real.log_prod (fun j _ ↦ hnonzero j), add_div, Finset.sum_div]
  · norm_num
    rw [mul_comm (k : ℝ), mul_div_cancel_right₀ _ hk']
  · exact pow_ne_zero _ (by norm_num)
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hnonzero j)

end EvenBeta
