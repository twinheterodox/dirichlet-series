module

public import ShiftedEvenBeta.Parameters

@[expose] public section

namespace ShiftedEvenBeta

open Real

/-- For r = 2 the square root of the rate bound U reduces to this product. -/
noncomputable def rate (m B a : ℕ) (K e u : ℝ) : ℝ :=
  e ^ (m - 1) * K ^ m * (u + 10) ^ (5 * (m * oddTotientSum B)) * (4 * e / 27) ^ a

theorem exp_upper : exp 1 < 68 / 25 := exp_one_lt_d9.trans (by norm_num)

private theorem uniform_log_cost : log (1001/50) < 3 := by
  have h : (163/60 : ℝ) < exp 1 := (by norm_num : (163/60 : ℝ) < 2.7182818283).trans exp_one_gt_d9
  have hh := log_lt_log (show (0 : ℝ) < 1001/50 by norm_num)
    ((show (1001/50 : ℝ) < (163/60)^3 by norm_num).trans
      (pow_lt_pow_left₀ h (by norm_num) (by decide)))
  rw [log_pow, log_exp] at hh
  norm_num at hh
  exact hh

private theorem uniform_log_loss : log (4 * (68/25) / 27) < -(9/10) := by
  have h : (4 * (68/25) / 27 : ℝ)^10 * (68/25)^9 < 1 := by norm_num
  have hh := (log_neg_iff (by positivity)).2 h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hh
  have he := log_lt_log (exp_pos _) exp_upper
  rw [log_exp] at he
  norm_num at hh
  linarith only [hh, he]

private theorem uniform_log_derivative : log (68/25) < 11/10 := by
  have h : (163/60 : ℝ) < exp 1 := (by norm_num : (163/60 : ℝ) < 2.7182818283).trans exp_one_gt_d9
  have h₁ := log_lt_log (show (0 : ℝ) < (68/25)^10 by positivity)
    ((show (68/25 : ℝ)^10 < (163/60)^11 by norm_num).trans
      (pow_lt_pow_left₀ h (by norm_num) (by decide)))
  rw [log_pow, log_pow, log_exp] at h₁
  norm_num at h₁
  linarith only [h₁]

/-- The second uniform test only uses the upper bound on K in Section 8. -/
theorem uniform_rate {m B : ℕ} (hm : Odd m) (hB : 0 < B)
    {K : ℝ} (hK : 0 < K)
    (hKmax : K ≤ 2 ^ (5 * oddTotientSum B) *
      (↑(2 * B - 1 : ℕ) : ℝ) ^ (8 * oddTotientSum B)) :
    rate m B (uniformOrder m B) K (68/25) (1/100) < 1 := by
  let D := oddTotientSum B
  let M := 2 * B - 1
  let a := uniformOrder m B
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by unfold M; omega)
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hB.trans_le (count_le_grid B)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm.pos
  have hKlog : log K ≤ 5 * (D : ℝ) * log 2 + 8 * (D : ℝ) * log M := by
    have h : K ≤ 2 ^ (5 * D) * (M : ℝ) ^ (8 * D) := hKmax
    have ht := log_le_log hK h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at ht
    push_cast at ht
    exact ht
  have hcost : log 2 + log (1001/100) < 3 := by
    rw [← log_mul (by norm_num) (by norm_num), show (2 : ℝ)*(1001/100) = 1001/50 by norm_num]
    exact uniform_log_cost
  have ha : (m : ℝ) * D * (18 + (80/9) * log M) ≤ a := uniformOrder_lower m B
  have hmd : (m : ℝ) ≤ m * (D : ℝ) := le_mul_of_one_le_right hm'.le hD
  unfold rate
  rw [show (1/100 : ℝ) + 10 = 1001/100 by norm_num]
  apply (log_neg_iff (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    Nat.cast_sub (show 1 ≤ m from hm.pos)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hKlog hm'.le
  have h₂ := mul_lt_mul_of_pos_left hcost (show (0:ℝ) < 5 * ((m:ℝ) * D) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left uniform_log_loss.le (Nat.cast_nonneg (α := ℝ) a)
  have h₄ := mul_le_mul_of_nonneg_left uniform_log_derivative.le
    (sub_nonneg.mpr (show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m from hm.pos)))
  change ((m : ℝ) - 1) * _ + _ + 5 * ((m : ℝ) * D) * _ + (a : ℝ) * _ < _
  linarith only [hm', hmd, ha, h₁, h₂, h₃, h₄]

end ShiftedEvenBeta
