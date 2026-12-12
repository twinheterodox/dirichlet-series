module

public import ShiftedEvenBeta.Certificates

@[expose] public section

namespace ShiftedEvenBeta

open Real Certificates

noncomputable def sharpOrder (m : ℕ) := 2 * ⌈(879 * (m : ℝ) - 50) / 100⌉₊

theorem sharpOrder_lower (m : ℕ) : 879 * m ≤ 50 * sharpOrder m + 50 := by
  have h := Nat.le_ceil ((879 * (m : ℝ) - 50) / 100)
  have hh : 879 * (m : ℝ) ≤ 50 * (sharpOrder m : ℝ) + 50 := by
    unfold sharpOrder
    push_cast
    linarith
  exact_mod_cast hh

theorem sharpOrder_ratio {m : ℕ} (hm : Odd m) : 52*m ≤ 3*sharpOrder m := by
  have h := sharpOrder_lower m
  have he : Even (sharpOrder m) := by simp [sharpOrder]
  obtain ⟨t, ht⟩ := hm
  obtain ⟨k, hk⟩ := he
  by_cases h₀ : t = 0
  · subst t
    omega
  by_cases h₁ : t = 1
  · subst t
    omega
  omega

theorem sharp_saddle {m : ℕ} (hm : Odd m) : saddle m 1 (sharpOrder m) (1/100) < 1 := by
  have hD : oddTotientSum 1 = 1 := by decide
  have he : saddle m 1 (sharpOrder m) (1/100) =
      (1001:ℝ)^m * (401/601:ℝ)^(sharpOrder m) := by norm_num [saddle, hD]
  have hb : (1001:ℝ)^3 * (401/601:ℝ)^52 < 1 := by norm_num
  have hl := pow_lt_one₀ (show (0:ℝ) ≤ 1001^3 * (401/601)^52 by positivity) hb hm.pos.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul] at hl
  have ht := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 401/601 by norm_num)
    (show (401/601 : ℝ) ≤ 1 by norm_num) (sharpOrder_ratio hm)
  rw [he]
  by_contra! h
  have hh := one_le_pow₀ h (n := 3)
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 3, Nat.mul_comm (sharpOrder m) 3] at hh
  exact (not_lt_of_ge hh) ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hl)

noncomputable def eStar : ℝ := (num : ℝ) / den

private theorem eStar_pos : 0 < eStar := by norm_num [eStar, num, den]

private theorem sharp_rat :
    (4 * eStar / 27)^879 * (1001/50)^250 * eStar^50 < 1 := by
  have hj : 4 * eStar / 27 = (4 * (num : ℝ)) / (27 * den) := by
    unfold eStar
    have hd : (0:ℝ) < den := by norm_num [den]
    field_simp
  have hd : (0:ℝ) < den := by norm_num [den]
  rw [hj, eStar, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
    div_lt_one (by positivity)]
  exact_mod_cast (show (4*num)^879 * 1001^250 * num^50 < (27*den)^879 * 50^250 * den^50 by
    decide +kernel)

private theorem sharp_logs :
    879*log (4*eStar/27) + 250*log (1001/50) + 50*log eStar < 0 ∧
    0 < log (4*eStar/27) + log eStar ∧ log (4*eStar/27) < 0 := by
  have hp := eStar_pos
  refine ⟨?_, ?_, ?_⟩
  · have h := (log_neg_iff (by positivity)).2 sharp_rat
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow] at h
    push_cast at h
    exact h
  · rw [← log_mul (by positivity) hp.ne']
    apply log_pos
    norm_num [eStar, num, den]
  · apply log_neg (by positivity)
    norm_num [eStar, num, den]

theorem sharp_rate {m : ℕ} (hm : Odd m) :
    rate m 1 (sharpOrder m) (normalizer 1) eStar (1/100) < 1 := by
  have hp := eStar_pos
  have hD : oddTotientSum 1 = 1 := by decide
  have hK : normalizer 1 = 2^5 := by decide +kernel
  have he : rate m 1 (sharpOrder m) (normalizer 1) eStar (1/100) =
      eStar^(m-1) * (1001/50)^(5*m) * (4*eStar/27)^sharpOrder m := by
    rw [rate, hD, hK, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_assoc (eStar ^ _),
      ← mul_pow, show (2:ℝ)*(1/100+10) = 1001/50 by norm_num]
  rw [he]
  apply (log_neg_iff (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub (show 1 ≤ m from hm.pos)]
  push_cast
  obtain ⟨hs, ht, hneg⟩ := sharp_logs
  have ha : 879 * (m:ℝ) ≤ 50 * sharpOrder m + 50 := by exact_mod_cast sharpOrder_lower m
  linarith only [mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hm.pos),
    ht, mul_le_mul_of_nonpos_right ha hneg.le]

theorem sharp_of_construction (build : FormsConstruction) {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (sharpEndpoint m) ∧ 100 * sharpEndpoint m < 1858 * m := by
  have hD : oddTotientSum 1 = 1 := by decide
  have hd : 5 * (m * oddTotientSum 1) < sharpOrder m := by
    rw [hD, mul_one]
    have := sharpOrder_ratio hm
    have := hm.pos
    omega
  refine ⟨?_, sharpEndpoint_lt hm⟩
  rw [show sharpEndpoint m = sharpOrder m + m - 1 by
    change m - 1 + sharpOrder m = _
    have := hm.pos
    omega]
  exact count_of_tests build hm (by decide : 0 < 1) (by simp [sharpOrder]) hd
    (by norm_num : (0 : ℝ) < 1/100) exp_lt (sharp_saddle hm) (sharp_rate hm)

end ShiftedEvenBeta
