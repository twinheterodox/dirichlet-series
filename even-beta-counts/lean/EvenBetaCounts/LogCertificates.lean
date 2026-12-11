module

public import EvenBetaCounts.Endpoints
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace EvenBetaCounts

/-- The first `m` odd terms of the logarithm series, in rational arithmetic. -/
def logSeries (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => logSeries z m + 2 * z ^ (2 * m + 1) / (2 * (m : ℚ) + 1)

def logError (z : ℚ) (m : ℕ) : ℚ := 2 * z ^ (2 * m + 1) / (1 - z ^ 2)

private theorem logSeries_cast (z : ℚ) (m : ℕ) :
    (logSeries z m : ℝ) = 2 * ∑ i ∈ Finset.range m, (z : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  induction m with
  | zero => simp [logSeries]
  | succ m ih =>
    rw [logSeries, Rat.cast_add, ih, Finset.sum_range_succ, mul_add]
    push_cast
    ring

private theorem logSeries_bound {y : ℚ} (hy : 1 ≤ y) (m : ℕ) :
    let z := (y - 1) / (y + 1)
    (logSeries z m : ℝ) ≤ Real.log (y : ℝ) ∧
      Real.log (y : ℝ) ≤ ((logSeries z m + logError z m : ℚ) : ℝ) := by
  dsimp only
  let z := (y - 1) / (y + 1)
  change (logSeries z m : ℝ) ≤ _ ∧ _ ≤ ((logSeries z m + logError z m : ℚ) : ℝ)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hz : (z : ℝ) = ((y : ℝ) - 1) / ((y : ℝ) + 1) := by simp [z]
  have hypos : 0 < (y : ℝ) + 1 := by linarith
  have hz0 : (0 : ℝ) ≤ z := by rw [hz]; positivity
  have hz1 : (z : ℝ) < 1 := by rw [hz, div_lt_one hypos]; linarith
  have hre : (1 + (z : ℝ)) / (1 - (z : ℝ)) = y := by
    have hd : 1 - (z : ℝ) ≠ 0 := by linarith
    apply (div_eq_iff hd).2
    rw [hz]
    field_simp
    ring
  rw [Rat.cast_add, logSeries_cast]
  have hlo := Real.sum_range_le_log_div hz0 hz1 m
  have hup := Real.log_div_le_sum_range_add hz0 hz1 m
  rw [hre] at hlo hup
  constructor
  · linarith
  · have h2 := mul_le_mul_of_nonneg_left hup (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_add] at h2
    refine h2.trans_eq ?_
    push_cast [logError]
    ring

/-- Range reduction of a positive integer to `[1,2)`. -/
def logReduced (n : ℕ) : ℚ := ((n : ℚ) - (2 ^ Nat.log 2 n : ℕ)) /
  ((n : ℚ) + (2 ^ Nat.log 2 n : ℕ))

def logLower (n : ℕ) : ℚ := logSeries (logReduced n) 10 + (Nat.log 2 n : ℚ) * logSeries (1 / 3) 10

def logUpper (n : ℕ) : ℚ := logLower n + logError (logReduced n) 10 +
  (Nat.log 2 n : ℚ) * logError (1 / 3) 10

/-- Certified enclosure of natural logarithms by executable rational bounds. -/
theorem log_nat_bounds {n : ℕ} (hn : 0 < n) :
    (logLower n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUpper n : ℝ) := by
  let j := Nat.log 2 n
  let d : ℕ := 2 ^ j
  let y : ℚ := (n : ℚ) / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hy : 1 ≤ y := (le_div_iff₀ hdq).2 (by
    rw [one_mul]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  have eqz : (y - 1) / (y + 1) = logReduced n := by
    dsimp only [y, logReduced]
    change (((n : ℚ) / d) - 1) / (((n : ℚ) / d) + 1) = ((n : ℚ) - d) / ((n : ℚ) + d)
    have hh : 0 < (n : ℚ) + d := by positivity
    have hh' : 0 < (n : ℚ) / d + 1 := by positivity
    field_simp
  have hyb := logSeries_bound hy 10
  dsimp only at hyb
  rw [eqz] at hyb
  have ht := logSeries_bound (show (1 : ℚ) ≤ 2 by norm_num) 10
  have h23 : ((2 : ℚ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  dsimp only at ht
  rw [h23, Rat.cast_ofNat] at ht
  have hlog : Real.log (n : ℝ) = Real.log (y : ℝ) + (j : ℝ) * Real.log 2 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [show (y : ℝ) = (n : ℝ) / d by simp [y], Real.log_div hn'.ne' hd'.ne']
    rw [show (d : ℝ) = (2 : ℝ) ^ j by simp [d], Real.log_pow]
    ring
  have h1 := add_le_add hyb.1 (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg j))
  have h2 := add_le_add hyb.2 (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg j))
  rw [hlog]
  simp only [logLower, logUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  constructor
  · exact h1
  · push_cast at h2
    dsimp only [j] at h2
    linarith

end EvenBetaCounts
