module

public import EvenBeta.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Exact parameter inequalities from the last section of the paper. -/

namespace EvenBeta

def cutoffRatio : ℚ := 34 / 25
def r : ℚ := 39 / 10
def kappa : ℚ := 529 / 50
def omega : ℚ := 12

theorem rank_slope : (9 / 25 : ℚ) * (kappa - 2 * r) = 1251 / 1250 := by
  norm_num [kappa, r]

theorem rank_parameters (m : ℕ) :
    (9 * (m : ℚ) + 1) * (kappa - 2 * r) + omega > 25 * (m : ℚ) := by
  have h : (0 : ℚ) ≤ m := by positivity
  norm_num [kappa, r, omega]
  linarith

/-- The rational bound on the logarithm used to certify the paper's constant. -/
theorem log_r_gt : (34 / 25 : ℝ) < Real.log (39 / 10) := by
  have h := Real.exp_bound (x := (17 / 25 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  have h' := (abs_le.mp h).2
  have hsmall : Real.exp (17 / 25 : ℝ) < 987 / 500 := by
    norm_num [Finset.sum_range_succ] at h'
    linarith
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  have hadd : (34 / 25 : ℝ) = 17 / 25 + 17 / 25 := by norm_num
  rw [hadd, Real.exp_add]
  have hp := Real.exp_pos (17 / 25 : ℝ)
  nlinarith only [hp, hsmall, sq_nonneg (Real.exp (17 / 25 : ℝ) - 987 / 500)]

/-- The limiting constant along multiples of 34. -/
noncomputable def limitingConstant : ℝ :=
  ((r : ℝ) * Real.log (r : ℝ)) /
    (((r : ℝ) ^ 2 * Real.log (r : ℝ) / 2 + (kappa : ℝ)) * Real.sqrt (cutoffRatio : ℝ))

/-- A rational margin strong enough for the passage to arbitrary cutoffs. -/
theorem limitingConstant_gt : (43 / 200 : ℝ) < limitingConstant := by
  have hlog := log_r_gt
  have hlogpos : 0 < Real.log (39 / 10 : ℝ) := by linarith
  have hroot : Real.sqrt (34 / 25 : ℝ) < 1167 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1167 / 1000)]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  have hden : 0 < ((39 / 10 : ℝ) ^ 2 * Real.log (39 / 10 : ℝ) / 2 + 529 / 50) := by
    positivity
  unfold limitingConstant
  push_cast [r, kappa, cutoffRatio]
  apply (lt_div_iff₀ (mul_pos hden (Real.sqrt_pos.2 (by norm_num)))).2
  calc
    (43 / 200 : ℝ) * (((39 / 10 : ℝ) ^ 2 * Real.log (39 / 10 : ℝ) / 2 + 529 / 50) *
        Real.sqrt (34 / 25)) ≤
      (43 / 200 : ℝ) * (((39 / 10 : ℝ) ^ 2 * Real.log (39 / 10 : ℝ) / 2 + 529 / 50) *
        (1167 / 1000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot.le hden.le) (by norm_num)
    _ < (39 / 10 : ℝ) * Real.log (39 / 10 : ℝ) := by linarith only [hlog]

/-- The last step of Theorem 1. A lower bound with strict slack at multiples
of 34 gives the published constant even after rounding down the cutoff. -/
theorem lower_bound_of_multiples
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (43 / 200 : ℝ) * Real.sqrt ((34 * n : ℕ) / Real.log (34 * n : ℕ)) ≤
        (evenBetaDimension (34 * n) : ℝ)) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (21 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) ≤
        (evenBetaDimension s : ℝ) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max 3400 (34 * N), ?_⟩
  intro s hs _
  have hlarge : 3400 ≤ s := (le_max_left _ _).trans hs
  have hstart : 34 * N ≤ s := (le_max_right _ _).trans hs
  let t := 34 * (s / 34)
  have ht : t ≤ s := by dsimp [t]; omega
  have htgap : s ≤ t + 33 := by dsimp [t]; omega
  have hN' : N ≤ s / 34 := by omega
  have ht' : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hts : (t : ℝ) ≤ s := by exact_mod_cast ht
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos ht'
  have hlogts : Real.log (t : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by linarith) hts
  have hlogs : 0 < Real.log (s : ℝ) := hlogt.trans_le hlogts
  have hcloser : (99 / 100 : ℝ) * (s : ℝ) ≤ t := by
    have hgap : (s : ℝ) ≤ (t : ℝ) + 33 := by exact_mod_cast htgap
    have hs' : (3400 : ℝ) ≤ s := by exact_mod_cast hlarge
    linarith
  have hratio : (99 / 100 : ℝ) ^ 2 * ((s : ℝ) / Real.log (s : ℝ)) ≤
      (t : ℝ) / Real.log (t : ℝ) := by
    calc
      _ ≤ (99 / 100 : ℝ) * ((s : ℝ) / Real.log (s : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((99 / 100 : ℝ) * (s : ℝ)) / Real.log (s : ℝ) := by rw [mul_div_assoc]
      _ ≤ (t : ℝ) / Real.log (s : ℝ) := div_le_div_of_nonneg_right hcloser hlogs.le
      _ ≤ (t : ℝ) / Real.log (t : ℝ) := div_le_div_of_nonneg_left (by positivity) hlogt hlogts
  have hroot := Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 100)] at hroot
  calc
    _ ≤ (43 / 200 : ℝ) * ((99 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (43 / 200 : ℝ) * Real.sqrt ((t : ℝ) / Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ ≤ (evenBetaDimension t : ℝ) := hN _ hN'
    _ ≤ (evenBetaDimension s : ℝ) := by exact_mod_cast evenBetaDimension_mono ht

end EvenBeta
