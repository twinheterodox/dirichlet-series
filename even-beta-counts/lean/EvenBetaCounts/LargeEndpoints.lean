module

public import EvenBetaCounts.TotientEstimate
public import EvenBetaCounts.FiniteChecks

@[expose] public section

namespace EvenBetaCounts

open Real

private noncomputable def a : ℝ := 3 / π^2
private noncomputable def b : ℝ := 22 / 15

private theorem a_pos : 0 < a := by unfold a; positivity
private theorem b_pos : 0 < b := by norm_num [b]
private theorem a_lower : (147 / 484 : ℝ) < a := by
  have hp : π < 22 / 7 := Real.pi_lt_d4.trans (by norm_num)
  have hs := pow_lt_pow_left₀ hp Real.pi_pos.le (n := 2) (by decide)
  unfold a
  apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  nlinarith only [hs]

private noncomputable def tcost (x : ℝ) : ℝ :=
  2 * (log x + b) * ((log x + 2) / a + 2) / (x * (1 - 1/x)^2)

private noncomputable def gap (x : ℝ) : ℝ := log (45 * a * (log x + b)) - 2 * b

private theorem log_256 : (11 / 2 : ℝ) < log 256 ∧ log 256 < 111 / 20 := by
  rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
  constructor <;> norm_num <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem tcost_le {x : ℝ} (hx : 256 ≤ x) : tcost x ≤ tcost 256 := by
  have hpos : 0 < x := by linarith
  have h256 : (0 : ℝ) < 256 := by norm_num
  have he : Real.exp 2 ≤ 256 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2]
  have hlog := Real.log_div_sqrt_antitoneOn he (he.trans hx) hx
  have hs : Real.sqrt 256 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hlogx : 0 ≤ log x := Real.log_nonneg (by linarith)
  have hlogs : 0 ≤ log (256 : ℝ) := Real.log_nonneg (by norm_num)
  have hs256 : 0 < Real.sqrt (256 : ℝ) := Real.sqrt_pos.2 h256
  have ha := a_pos
  have hb := b_pos
  have h₁ : (log x + b) / Real.sqrt x ≤ (log 256 + b) / Real.sqrt 256 := by
    simp only [add_div]
    exact add_le_add hlog (div_le_div_of_nonneg_left hb.le hs256 hs)
  have h₂ : ((log x + 2) / a + 2) / Real.sqrt x ≤ ((log 256 + 2) / a + 2) / Real.sqrt 256 := by
    have hh : (log x + 2) / Real.sqrt x ≤ (log 256 + 2) / Real.sqrt 256 := by
      simp only [add_div]
      exact add_le_add hlog (div_le_div_of_nonneg_left (by norm_num) hs256 hs)
    have heq (y : ℝ) : ((log y + 2) / a + 2) / Real.sqrt y =
        (log y + 2) / Real.sqrt y / a + 2 / Real.sqrt y := by
      rw [add_div, div_right_comm (log y + 2)]
    rw [heq x, heq 256]
    exact add_le_add (div_le_div_of_nonneg_right hh ha.le)
      (div_le_div_of_nonneg_left (by norm_num) hs256 hs)
  have href : 1 - 1 / (256 : ℝ) ≤ 1 - 1 / x := sub_le_sub_left (one_div_le_one_div_of_le h256 hx) _
  have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num) href 2
  have hrew (y : ℝ) (hy : 0 < y) : tcost y =
      (2 * ((log y + b) / Real.sqrt y) * (((log y + 2) / a + 2) / Real.sqrt y)) / (1 - 1/y)^2 := by
    unfold tcost
    rw [show y * (1 - 1/y)^2 = (Real.sqrt y)^2 * (1 - 1/y)^2 by rw [Real.sq_sqrt hy.le]]
    simp only [div_eq_mul_inv, mul_inv_rev, pow_succ]
    ring
  rw [hrew x hpos, hrew 256 h256]
  refine div_le_div₀ (by positivity) ?_ (by norm_num) hsq
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    (by positivity) (by positivity)

private theorem gap_le {x : ℝ} (hx : 256 ≤ x) : gap 256 ≤ gap x := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 256) hx
  have ha := a_pos
  have hb := b_pos
  have hpos : 0 ≤ Real.log (256 : ℝ) := Real.log_nonneg (by norm_num)
  unfold gap
  apply sub_le_sub_right
  apply Real.log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)

private theorem tcost_base : tcost 256 < 3 / 2 := by
  have ha := a_pos
  have hb := b_pos
  have hlow := a_lower
  have hlog : 0 ≤ log (256 : ℝ) := log_256.1.le.trans' (by norm_num)
  have he : (log 256 + 2) / a < (111/20 + 2) / (147/484 : ℝ) := by
    apply (div_lt_div_iff₀ ha (by norm_num)).2
    have h₁ : (log 256 + 2) * (147/484 : ℝ) < (111/20 + 2) * (147/484 : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [log_256.2]) (by norm_num)
    have h₂ := mul_lt_mul_of_pos_left hlow (by norm_num : (0 : ℝ) < 111/20 + 2)
    exact h₁.trans h₂
  have hmul : 2 * (log 256 + b) * ((log 256 + 2) / a + 2) <
      2 * (111/20 + b) * ((111/20 + 2) / (147/484 : ℝ) + 2) := by
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    · linarith only [log_256.2]
    · linarith only [he]
    · positivity
    · positivity
  unfold tcost
  refine (div_lt_div_of_pos_right hmul (by norm_num)).trans ?_
  norm_num [b]

private theorem gap_base : 3 / 2 < gap 256 := by
  have ha := a_pos
  have hb := b_pos
  have h95 : (95 : ℝ) < 45 * a * (log 256 + b) := by
    have h₁ : (95 : ℝ) < 45 * (147/484) * (11/2 + b) := by norm_num [b]
    refine h₁.trans ?_
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    · linarith only [a_lower]
    · linarith only [log_256.1]
    · positivity
    · positivity
  have hpow : Real.exp 1 ^ 9 < (95 : ℝ)^2 := by
    have hlt : Real.exp 1 < (11/4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    exact (pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  have hlog : (9/2 : ℝ) < Real.log 95 := by
    have h := Real.log_lt_log (pow_pos (Real.exp_pos 1) 9) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at h
    norm_num at h
    linarith only [h]
  have h := Real.log_lt_log (by norm_num) h95
  unfold gap
  norm_num [b] at h ⊢
  linarith only [h, hlog]

/-- The cost decreases by writing it as a product of log/sqrt terms;
the available margin increases. -/
theorem countBound_before_large_endpoint {k s : ℕ} (hk : 256 ≤ k) (hs : 3 ≤ s)
    (hst : s ≤ countEndpoint k - 2) : countBound s < ((k - 1 : ℕ) : ℝ) := by
  let x : ℝ := k
  have hx : (256 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hl : 0 ≤ log x := Real.log_nonneg (by linarith)
  have ha := a_pos
  have hb := b_pos
  let q := 1 + (log x + 2) / (a*x)
  let U := 45*a*x^2*(log x+b)*q
  have hq : 1 ≤ q := by dsimp [q]; exact le_add_of_nonneg_right (by positivity)
  have hq0 : 0 < q := by linarith
  have hL : 0 < log x + b := by linarith
  have hU : 0 < U := by dsimp only [U]; positivity
  have herr : 2 * (log x + b) * q / (1 - 1/x)^2 ≤ 2 * (log x+b) + tcost x := by
    have hx' : x ≠ 0 := hx0.ne'
    have hb' : a ≠ 0 := a_pos.ne'
    have he : 2 * (log x+b) + tcost x - 2 * (log x + b) * q / (1 - 1/x)^2 =
        2 * (log x+b) / (x-1)^2 := by
      unfold tcost
      dsimp only [q]
      have hn' : x - 1 ≠ 0 := hx1.ne'
      have hr : 1 - 1 / x = (x-1)/x := by field_simp
      rw [hr]
      field_simp
      ring
    have hpos : 0 ≤ 2 * (log x+b) / (x-1)^2 := by positivity
    linarith only [he, hpos]
  have hgap : tcost x < gap x := (tcost_le hx).trans_lt (tcost_base.trans (gap_base.trans_le (gap_le hx)))
  have hlogU : log U = 2*log x + log (45*a*(log x+b)) + log q := by
    dsimp only [U]
    rw [Real.log_mul (by positivity) hq0.ne', Real.log_mul (by positivity) hL.ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hx0.ne'), Real.log_pow]
    rw [Real.log_mul (by positivity) hL.ne']
    ring
  have hqlog := Real.log_nonneg hq
  have hcompare : 2 * (log x+b) * q / (1 - 1/x)^2 < log U := by
    unfold gap at hgap
    linarith only [herr, hgap, hlogU, hqlog]
  have hrat : (2 * π^2 / 135) * U < (x-1)^2 * log U := by
    have hp : 0 < (1 - 1/x)^2 := by
      apply sq_pos_of_pos
      have h := (div_lt_iff₀ hx0).mpr (show (1 : ℝ) < 1*x by linarith)
      linarith
    have h := (div_lt_iff₀ hp).mp hcompare
    have h' := mul_lt_mul_of_pos_right h (sq_pos_of_pos hx0)
    have he : (2 * π^2 / 135) * U = (2 * (log x+b) * q) * x^2 := by
      dsimp only [U, a]
      field_simp [Real.pi_pos.ne']
      ring
    have hr : (1 - 1/x)^2 * x^2 = (x-1)^2 := by field_simp
    rw [mul_assoc (log U), hr, mul_comm (log U)] at h'
    rwa [he]
  have hupper : (totientSum k : ℝ) * (66 + 45*log x) ≤ U := by
    have h := totientSum_le (by omega : 0 < k)
    change (totientSum k : ℝ) ≤ a * x^2 + x * (log x + 2) at h
    have he : U = (a * x^2 + x * (log x+2)) * (66 + 45*log x) := by
      dsimp only [U, q, b]
      field_simp [a_pos.ne', hx0.ne']
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  let C := ⌈(totientSum k : ℝ) * (33 + (45/2)*log x)⌉₊
  have hc : s ≤ 2 * C - 2 := hst
  have hC : 1 ≤ C := by omega
  have hsc : (s : ℝ) ≤ 2 * ((C-1 : ℕ) : ℝ) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
    exact_mod_cast (show s ≤ 2 * (C-1) by omega)
  have hceil : ((C-1 : ℕ) : ℝ) < (totientSum k : ℝ) * (33 + (45/2)*log x) :=
    Nat.lt_ceil.mp (show C-1 < C by omega)
  have hsu : (s : ℝ) ≤ U := hsc.trans ((by nlinarith only [hceil] :
    2 * ((C-1 : ℕ) : ℝ) ≤ (totientSum k : ℝ) * (66 + 45*log x)).trans hupper)
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogS : 0 < log (s : ℝ) := Real.log_pos (by linarith)
  have hlogU' : 0 < log U := Real.log_pos (by linarith)
  have hmono := Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans hs3)
    (Real.exp_one_lt_three.le.trans (hs3.trans hsu)) hsu
  have hdiv : (s : ℝ) / log s ≤ U / log U := by
    simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos hlogU' hU) hmono
  have hfinal : (2 * π^2 / 135) * ((s : ℝ) / log s) < (x-1)^2 := by
    refine (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_lt ?_
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hlogU').mpr hrat
  apply countBound_lt_of_sq hs
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  change (2 * π^2 / 135) * (s : ℝ) < (x-1)^2 * log s
  apply (div_lt_iff₀ hlogS).mp
  simpa only [mul_div_assoc] using hfinal

end EvenBetaCounts
