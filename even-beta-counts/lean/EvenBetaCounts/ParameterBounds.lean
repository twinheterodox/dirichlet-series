module

public import EvenBetaCounts.Construction
public import EvenBetaCounts.EndpointReduction

@[expose] public section

namespace EvenBetaCounts

open Real

noncomputable def saddleTest (B r S : ℕ) (u : ℝ) : ℝ :=
  ((u + (2*r+4 : ℕ)) / u) ^ (4 * totientSum B) *
    ((u + r) / (u + r + 4)) ^ S

noncomputable def rateTest (B r S : ℕ) (u : ℝ) : ℝ :=
  ((68/25 : ℝ) * 4) ^ (4*S) * (normalizer B (2*r+4) : ℝ)^4 *
    ((2*r+4 : ℕ) + u) ^ (4 * totientSum B * (2*r+4)) *
    (((r : ℝ)^r) / (((r+4 : ℕ) : ℝ)^(r+4))) ^ S

private theorem uniform_log_cost : log (901 / 50) < 29 / 10 := by
  have h₁ : (901/50 : ℝ)^10 < (163/60 : ℝ)^29 := by norm_num
  have h₂ : (163/60 : ℝ) < exp 1 := (by norm_num : (163/60 : ℝ) < 2.7182818283).trans exp_one_gt_d9
  have hh := log_lt_log (by norm_num) (h₁.trans (pow_lt_pow_left₀ h₂ (by norm_num) (by decide)))
  rw [log_pow, log_pow, log_exp] at hh
  norm_num at hh
  linarith

private theorem uniform_log_gain :
    (11 * log 11 - 7 * log 7) / 4 - log 4 - log (68/25) > 4 / 5 := by
  have hc : ((((4 * (68/25) : ℝ)^4 * (7:ℝ)^7 / 11^11)^5) * (68/25 : ℝ)^16) < 1 := by norm_num
  have hh := (log_neg_iff (by positivity)).2 hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at hh
  norm_num at hh
  have hE : exp 1 < (68/25 : ℝ) := exp_one_lt_d9.trans (by norm_num)
  have hE' := log_lt_log (exp_pos _) hE
  rw [log_exp] at hE'
  linarith only [hh, hE']

/-- The uniform parameters meet the two numerical tests. -/
theorem uniform_parameter_bounds {B : ℕ} (hB : 0 < B) :
    18 * totientSum B < countEndpoint B + 1 ∧
    saddleTest B 7 (countEndpoint B + 1) (1/50) < 1 ∧
    rateTest B 7 (countEndpoint B + 1) (1/50) < 1 := by
  let D := totientSum B
  let S := countEndpoint B + 1
  have hD : 0 < D := hB.trans_le (self_le_totientSum B)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hS : (0 : ℝ) < S := by dsimp [S]; positivity
  have hlog := Real.log_natCast_nonneg B
  have hceil := Nat.le_ceil ((D : ℝ) * (33 + 45/2 * log B))
  have hs : (D : ℝ) * (66 + 45 * log B) + 1 ≤ (S : ℝ) := by
    dsimp only [S, countEndpoint, D] at hceil ⊢
    push_cast
    linarith only [hceil]
  have hs66 : 66 * D ≤ S := by
    have hh : (66 : ℝ) * D ≤ (S : ℝ) := by
      nlinarith only [hs, mul_nonneg hDr.le hlog]
    exact_mod_cast hh
  refine ⟨by omega, ?_, ?_⟩
  · have hbase : (901 : ℝ)^4 * (351/551 : ℝ)^66 < 1 := by norm_num
    have hpow := pow_lt_one₀ (by positivity : (0 : ℝ) ≤ 901^4 * (351/551)^66) hbase hD.ne'
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
    have hle := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 351/551 by norm_num)
      (show (351/551 : ℝ) ≤ 1 by norm_num) hs66
    have he : saddleTest B 7 S (1/50) = (901 : ℝ)^(4*D) * (351/551 : ℝ)^S := by
      norm_num [saddleTest, D]
    rw [he]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt hpow
  · let K := normalizer B 18
    have hKr : (0 : ℝ) < K := by exact_mod_cast normalizer_pos B 18
    have hK : log (K : ℝ) ≤ 36 * (D : ℝ) * log B := by
      have hh : (K : ℝ) ≤ (B : ℝ)^(36*D) := by
        dsimp only [K, D]
        exact_mod_cast normalizer_le B 18
      have hh' := log_le_log hKr hh
      rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hh'
      exact hh'
    have he : rateTest B 7 S (1/50) =
        ((68/25 : ℝ) * 4)^(4*S) * (K : ℝ)^4 * (901/50 : ℝ)^(4*D*18) *
          ((7 : ℝ)^7 / (11 : ℝ)^11)^S := by
      norm_num [rateTest, D, K]
    rw [he]
    apply (log_neg_iff (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
    rw [show log ((68/25 : ℝ) * 4) = log (68/25) + log 4 by
      rw [log_mul (by norm_num) (by norm_num)],
      show log ((7 : ℝ)^7 / (11 : ℝ)^11) = 7 * log 7 - 11 * log 11 by
        rw [log_div (by positivity) (by positivity), log_pow, log_pow]; norm_num]
    push_cast
    have hcost := mul_lt_mul_of_pos_left uniform_log_cost hDr
    have hgain := mul_lt_mul_of_pos_right uniform_log_gain hS
    nlinarith only [hK, hcost, hgain, hs, hDr]

end EvenBetaCounts
