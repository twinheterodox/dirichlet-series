module

public import EvenBeta.RationalConstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

/-! For fixed pole order and fixed Laurent cutoffs, the counting bound has
an exponential rate. The exact equations contribute the growth of their
LCM, and the later equations contribute the sum of a decreasing list of
integer exponents of the geometric gain. -/

namespace EvenBeta

open Filter
open scoped Topology

private theorem tendsto_linear_div (u v : ℝ) :
    Tendsto (fun n : ℕ ↦ (u * (n : ℝ) + v) / (n : ℝ)) atTop (𝓝 u) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat v).const_add u
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [add_div, mul_div_cancel_right₀ _ hn']

theorem tendsto_log_linear_div (u v : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ Real.log (u * (n : ℝ) + v) / (n : ℝ)) atTop (𝓝 0) := by
  have harg := tendsto_atTop_add_const_right atTop v
    (tendsto_natCast_atTop_atTop.const_mul_atTop hu)
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp harg
  have h := hlog.mul (tendsto_linear_div u v)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [harg.eventually_gt_atTop (0 : ℝ)] with n hn
  dsimp
  rw [div_mul_div_comm, mul_comm (u * (n : ℝ) + v), mul_div_mul_right _ _ hn.ne']

private theorem tendsto_log_lcm_mul_div (w : ℕ) (hw : 0 < w) :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto (w * n) : ℝ) / (n : ℝ))
      atTop (𝓝 (w : ℝ)) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have harg := tendsto_natCast_atTop_atTop.const_mul_atTop hw'
  have h := (Chebyshev.tendsto_psi_div_atTop.comp harg).mul_const (w : ℝ)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have he : (w : ℝ) * (n : ℝ) = ((w * n : ℕ) : ℝ) := (Nat.cast_mul w n).symm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp
  rw [he, Chebyshev.psi_eq_log_lcmUpto, Nat.cast_mul]
  field_simp

theorem tendsto_log_exactHeight_div {a w : ℕ} (ha : 0 < a) (hw : 0 < w) :
    Tendsto (fun n : ℕ ↦ Real.log ((2 * exactHeight a n (w * n) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 ((a : ℝ) * w + Real.log 2)) := by
  let K := Real.log 2 + Real.log (a : ℝ) + Real.log (a.factorial : ℝ)
  have h₁ := tendsto_const_div_atTop_nhds_zero_nat K
  have h₂ := tendsto_log_linear_div 1 1 zero_lt_one
  have h₃ := (tendsto_log_lcm_mul_div w hw).const_mul (a : ℝ)
  have h₄ := (tendsto_log_linear_div (w : ℝ) 1 (by exact_mod_cast hw)).const_mul ((a : ℝ) + 1)
  have h₅ := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Real.log 2) atTop (𝓝 (Real.log 2)))
  have h := (((h₁.add h₂).add h₃).add h₄).add h₅
  simp only [zero_add, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hf' : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hL' : (Nat.lcmUpto (w * n) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero (w * n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hM : 0 < (w : ℝ) * (n : ℝ) + 1 := by positivity
  dsimp [K, exactHeight, momentScale]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- One integer bin count for each extra Laurent coefficient. -/
noncomputable def geometricBins (r : ℝ) (t : ℕ) (i : Fin t) : ℕ :=
  ⌈r ^ (t - i.val)⌉₊

private theorem sum_sub_fin (t : ℕ) :
    (∑ i : Fin t, ((t - i.val : ℕ) : ℝ)) = (t : ℝ) * (t + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_succ]
    have hsum : (∑ i : Fin t, ((t + 1 - i.succ.val : ℕ) : ℝ)) =
        ∑ i : Fin t, ((t - i.val : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp
    rw [hsum, ih]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_succ]
    ring

private theorem log_bin_product_le {r : ℝ} (hr : 1 ≤ r) (t : ℕ) :
    Real.log ((∏ i : Fin t, (2 * geometricBins r t i + 1) : ℕ) : ℝ) ≤
      (t : ℝ) * Real.log 5 + (t : ℝ) * (t + 1) / 2 * Real.log r := by
  have hi (i : Fin t) : 0 < r ^ (t - i.val) := pow_pos (by linarith) _
  have hbound (i : Fin t) : (2 * (geometricBins r t i : ℝ) + 1) ≤ 5 * r ^ (t - i.val) := by
    have h := Nat.ceil_lt_add_one (hi i).le
    have h₁ : 1 ≤ r ^ (t - i.val) := one_le_pow₀ hr
    unfold geometricBins
    linarith
  push_cast
  rw [Real.log_prod (fun i _ ↦ by positivity)]
  calc
    _ ≤ ∑ i : Fin t, Real.log (5 * r ^ (t - i.val)) :=
      Finset.sum_le_sum fun i _ ↦ Real.log_le_log (by positivity) (hbound i)
    _ = _ := by
      simp_rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (hi _).ne', Real.log_pow]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_sub_fin]
      simp [nsmul_eq_mul]

/-- Logarithmic coefficient rate for fixed `a`, `w` and `u`. The first
`w*n` coefficients vanish, and the next `u*n` have geometric shrinkage. -/
noncomputable def rationalLogRate (a w u : ℕ) (r : ℝ) : ℝ :=
  ((w : ℝ) * ((a : ℝ) * w + Real.log 2) + (u : ℝ) ^ 2 / 2 * Real.log r) /
    ((a : ℝ) - w)

private noncomputable def rateUpper (a w u : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ((w : ℝ) * (Real.log ((2 * exactHeight a n (w * n) : ℕ) : ℝ) / (n : ℝ)) +
    (u : ℝ) * (Real.log 5 / (n : ℝ)) +
    (u : ℝ) * ((u : ℝ) + 1 / (n : ℝ)) / 2 * Real.log r) /
      ((a : ℝ) - w + (a : ℝ) / (n : ℝ))

private theorem tendsto_rateUpper {a w : ℕ} (hw : 0 < w) (ha : w < a) (u : ℕ) (r : ℝ) :
    Tendsto (rateUpper a w u r) atTop (𝓝 (rationalLogRate a w u r)) := by
  have h₁ := (tendsto_log_exactHeight_div (hw.trans ha) hw).const_mul (w : ℝ)
  have h₂ := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 5)).const_mul (u : ℝ)
  have h₃ := ((((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (u : ℝ)).const_mul
    (u : ℝ)).div_const 2).mul_const (Real.log r)
  have h₄ := (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).const_add ((a : ℝ) - w)
  simp only [mul_zero, add_zero] at h₂ h₃ h₄
  have hd : (a : ℝ) - w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  unfold rateUpper rationalLogRate
  simpa only [Pi.div_def, add_zero, pow_two] using
    ((h₁.add h₂).add h₃).div h₄ hd

private theorem rationalHeight_pos {a n m t : ℕ} (ha : 0 < a) (G : Fin t → ℕ) :
    0 < rationalHeight a n m G := by
  have h₀ : 0 < exactHeight a n m := by
    unfold exactHeight
    have := momentScale_pos a m
    positivity
  have hb : 0 < (2 * exactHeight a n m) ^ m * ∏ i, (2 * G i + 1) :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) h₀) _)
      (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)
  unfold rationalHeight
  exact Real.rpow_pos_of_pos (by exact_mod_cast hb) _

private theorem log_rationalHeight_div_le {a w : ℕ} (ha : w < a)
    (u : ℕ) {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) :
    Real.log (rationalHeight a n (w * n) (geometricBins r (u * n))) / (n : ℝ) ≤
      rateUpper a w u r n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (w : ℝ) < a := by exact_mod_cast ha
  have hH : 0 < (2 * exactHeight a n (w * n) : ℕ) := by
    have h : 0 < exactHeight a n (w * n) := by
      unfold exactHeight
      have := momentScale_pos a (w * n)
      have := Nat.zero_le w |>.trans_lt ha
      positivity
    positivity
  let G := geometricBins r (u * n)
  have hprod : 0 < (∏ i, (2 * G i + 1) : ℕ) := Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hprod' : 0 < ((∏ i, (2 * G i + 1) : ℕ) : ℝ) := by exact_mod_cast hprod
  have hpow : 0 < (((2 * exactHeight a n (w * n)) ^ (w * n) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hH (w * n)
  have hdim : w * n ≤ a * (n + 1) := by
    exact (Nat.mul_le_mul_right n ha.le).trans (Nat.mul_le_mul_left a (Nat.le_succ n))
  have hdimEq : ((a * (n + 1) - w * n : ℕ) : ℝ) =
      ((a : ℝ) - w + (a : ℝ) / (n : ℝ)) * (n : ℝ) := by
    rw [Nat.cast_sub hdim]
    push_cast
    field_simp
    ring
  have hd : 0 < (a : ℝ) - w + (a : ℝ) / (n : ℝ) := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr ha') (by positivity)
  have hlog := log_bin_product_le hr (u * n)
  change Real.log ((∏ i, (2 * G i + 1) : ℕ) : ℝ) ≤ _ at hlog
  unfold rationalHeight
  rw [Nat.cast_mul, Real.log_rpow (mul_pos hpow hprod'), Real.log_mul hpow.ne' hprod'.ne',
    Nat.cast_pow, Real.log_pow, hdimEq]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hlog) (inv_nonneg.mpr (mul_nonneg hd.le hn'.le))) hn'.le)
  unfold rateUpper
  rw [Nat.cast_mul, Nat.cast_mul]
  apply le_of_eq
  field_simp
  push_cast
  ring

theorem eventually_rationalHeight_le {a w : ℕ} (hw : 0 < w) (ha : w < a)
    (u : ℕ) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, rationalHeight a n (w * n) (geometricBins r (u * n)) ≤
      Real.exp ((rationalLogRate a w u r + ε) * n) := by
  have h := (tendsto_rateUpper hw ha u r).eventually_lt_const
    (lt_add_of_pos_right (rationalLogRate a w u r) hε)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hp := rationalHeight_pos (hw.trans ha) (n := n) (m := w * n) (geometricBins r (u * n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hl := (log_rationalHeight_div_le ha u hr hn₀).trans hn.le
  rw [div_le_iff₀ hn'] at hl
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.mpr hl

theorem eventually_quantitative_laurent {a w : ℕ} (hw : 0 < w) (ha : w < a)
    (u : ℕ) {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Fin a × Fin (n + 1) → ℤ, c ≠ 0 ∧
        (∀ ij, (|c ij| : ℝ) ≤ Real.exp ((rationalLogRate a w u r + ε) * n)) ∧
        (∀ ν < w * n, laurentCoeff c ν = 0) ∧
        (∀ q : Fin (u * n), (|laurentCoeff c (w * n + q)| : ℝ) ≤
          Real.exp ((rationalLogRate a w u r + ε) * n) *
            laurentHeight a n (w * n + q) / r ^ (u * n - q.val)) ∧
        (∀ ν, (|laurentCoeff c ν| : ℝ) ≤
          Real.exp ((rationalLogRate a w u r + ε) * n) * laurentHeight a n ν) := by
  filter_upwards [eventually_rationalHeight_le hw ha u hr hε, eventually_gt_atTop (0 : ℕ)]
    with n h hn
  have hm : w * n < a * (n + 1) :=
    (Nat.mul_lt_mul_of_pos_right ha hn).trans_le (Nat.mul_le_mul_left a (Nat.le_succ n))
  obtain ⟨c, hc, hcoeff, hvan, hsmall, hall⟩ :=
    exists_quantitative_laurent hn hm (geometricBins r (u * n))
  refine ⟨c, hc, fun ij ↦ (hcoeff ij).trans h, hvan, ?_, ?_⟩
  · intro q
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < r) _)).2
    calc
      _ ≤ (|laurentCoeff c (w * n + q)| : ℝ) * (geometricBins r (u * n) q : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _)
      _ ≤ _ := (hsmall q).le.trans (mul_le_mul_of_nonneg_right h (by positivity))
  · exact fun ν ↦ (hall ν).trans (mul_le_mul_of_nonneg_right h (by positivity))

end EvenBeta
