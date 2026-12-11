module

public import EvenBetaCounts.Reduction
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace EvenBetaCounts

open Filter
open scoped Topology

/-- The constant factor four does not change the exponential rate of the LCM. -/
theorem tendsto_delta_root (S : ℕ) :
    Tendsto (fun n : ℕ ↦ (((4 * Nat.lcmUpto n : ℕ) : ℝ) ^ S) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (Real.exp 1 ^ S)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log 4)
  have hf := (ht.add Nat.tendsto_log_lcmUpto_div_atTop).const_mul (S : ℝ)
  have hh := Real.continuous_exp.continuousAt.tendsto.comp hf
  simp only [zero_add, mul_one] at hh
  rw [show Real.exp (S : ℝ) = Real.exp 1 ^ S by rw [← Real.exp_nat_mul, mul_one]] at hh
  refine hh.congr (fun n ↦ ?_)
  have hp : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  push_cast
  rw [Real.rpow_def_of_pos (pow_pos (by positivity) _), Real.log_pow,
    Real.log_mul (by norm_num) hp.ne']
  apply congrArg Real.exp
  change (S : ℝ) * (Real.log 4 / n + Real.log (Nat.lcmUpto n) / n) =
    (S : ℝ) * (Real.log 4 + Real.log (Nat.lcmUpto n)) * (n : ℝ)⁻¹
  ring

/-- An eventual strict geometric bound on the roots of the unscaled forms
implies convergence after clearing the LCM denominators. -/
theorem tendsto_cleared_of_root_le {F : ℕ → ℝ} {G : ℝ} {S : ℕ}
    (hG : 0 ≤ G) (hdec : G * Real.exp 1 ^ S < 1)
    (h : ∀ᶠ n in oddAtTop, |F n| ^ ((n : ℝ)⁻¹) ≤ G) :
    Tendsto (fun n ↦ (((4 * Nat.lcmUpto n : ℕ) : ℝ) ^ S) * F n) oddAtTop (𝓝 0) := by
  let E : ℕ → ℝ := fun n ↦ ((4 * Nat.lcmUpto n : ℕ) : ℝ) ^ S
  let t : ℝ := (1 + G * Real.exp 1 ^ S) / 2
  have ht : t < 1 := by dsimp [t]; linarith
  have ht' : 0 ≤ t := by dsimp [t]; positivity
  have he (n : ℕ) : 0 ≤ E n := by dsimp [E]; positivity
  have hl : Tendsto (fun n ↦ G * E n ^ ((n : ℝ)⁻¹)) oddAtTop (𝓝 (G * Real.exp 1 ^ S)) :=
    (tendsto_inf_left (tendsto_delta_root S)).const_mul G
  have hlt := hl.eventually_le_const (show G * Real.exp 1 ^ S < t by dsimp [t]; linarith)
  have hn : ∀ᶠ n : ℕ in oddAtTop, n ≠ 0 := (eventually_ne_atTop 0).filter_mono inf_le_left
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_inf_left (tendsto_pow_atTop_nhds_zero_of_lt_one ht' ht))
  filter_upwards [h, hlt, hn] with n hnG hnlt hn0
  change |E n * F n| ≤ t ^ n
  rw [abs_mul, abs_of_nonneg (he n)]
  have hv := mul_le_mul_of_nonneg_left hnG (Real.rpow_nonneg (he n) ((n : ℝ)⁻¹))
  rw [← Real.mul_rpow (he n) (abs_nonneg _)] at hv
  rw [mul_comm] at hnlt
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (he n) (abs_nonneg _)) ((n : ℝ)⁻¹))
    (hv.trans hnlt) n
  rwa [Real.rpow_inv_natCast_pow (mul_nonneg (he n) (abs_nonneg _)) hn0] at hh

end EvenBetaCounts
