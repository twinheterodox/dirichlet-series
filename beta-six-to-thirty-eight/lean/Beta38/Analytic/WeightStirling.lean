module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/WeightStirling.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CoreOutline

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Real

theorem log_factorial_upper {k : ℕ} (hk : k ≠ 0) :
    Real.log (k.factorial : ℝ) ≤ k * Real.log k - k + Real.log (2 * k) / 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf := Stirling.log_stirlingSeq_formula (m + 1)
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hpos := Stirling.stirlingSeq'_pos m
  have hlog : Real.log (Stirling.stirlingSeq (m + 1)) ≤ 1 := by
    calc Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
          Real.log_le_log hpos hanti
      _ = 1 - Real.log (√2) := by
          rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (by positivity),
            Real.log_exp]
      _ ≤ 1 := by
          have : 0 ≤ Real.log (√2) := Real.log_nonneg (by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
          linarith
  have hk0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiv : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log ((m + 1 : ℕ) : ℝ) - 1 := by
    rw [Real.log_div hk0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hdiv] at hf
  nlinarith

theorem log_factorial_lower {k : ℕ} (hk : k ≠ 0) :
    k * Real.log k - k ≤ Real.log (k.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling hk
  have h1 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

theorem Mr_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Mr n := by
  unfold Mr; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem alpha_pos (i : Fin 34) : 0 < alpha i := by
  unfold alpha
  have : 0 < profileA i := by fin_cases i <;> decide
  have : (0 : ℝ) < profileA i := by exact_mod_cast this
  positivity

theorem alpha_lt_one (i : Fin 34) : alpha i < 1 := by
  unfold alpha
  have : profileA i < 1000 := by fin_cases i <;> decide
  have : (profileA i : ℝ) < 1000 := by exact_mod_cast this
  rw [div_lt_one (by norm_num)]; exact this

theorem two_aN_eq (n : ℕ) (i : Fin 34) : ((2 * aN n i : ℕ) : ℝ) = Mr n * (2 * alpha i) := by
  simp only [aN, Mr, alpha]; push_cast; ring

theorem two_bN_eq (n : ℕ) : ((2 * bN n : ℕ) : ℝ) = Mr n * 2 := by
  simp only [bN, Mr]; push_cast; ring

theorem log_factorial_aN_le {n : ℕ} (hn : 1 ≤ n) (i : Fin 34) :
    Real.log ((2 * aN n i).factorial : ℝ) ≤
      ((2 * aN n i : ℕ) : ℝ) * Real.log (Mr n) + Mr n * fEnt (2 * alpha i) +
        Real.log (Mr n) + 3 := by
  have hM := Mr_pos hn
  have hα := alpha_pos i
  have hα1 := alpha_lt_one i
  have hk : 2 * aN n i ≠ 0 := by
    have : 0 < profileA i := by fin_cases i <;> decide
    simp only [aN]; positivity
  have h := log_factorial_upper hk
  rw [two_aN_eq] at h ⊢
  have hlog : Real.log (Mr n * (2 * alpha i)) = Real.log (Mr n) + Real.log (2 * alpha i) :=
    Real.log_mul hM.ne' (by positivity)
  have hlog2 : Real.log (2 * (Mr n * (2 * alpha i))) ≤ Real.log (Mr n) + 3 := by
    have h4 : Real.log (2 * (Mr n * (2 * alpha i))) ≤ Real.log (4 * Mr n) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) hM.ne'] at h4
    have : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hL : 0 ≤ Real.log (Mr n) := Real.log_nonneg (by
    unfold Mr; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [hlog] at h
  unfold fEnt
  nlinarith

theorem log_factorial_bN_ge {n : ℕ} (hn : 1 ≤ n) :
    ((2 * bN n : ℕ) : ℝ) * Real.log (Mr n) + Mr n * fEnt 2 ≤
      Real.log ((2 * bN n + 1).factorial : ℝ) := by
  have hM := Mr_pos hn
  have hk : 2 * bN n ≠ 0 := by simp only [bN]; omega
  have h := log_factorial_lower hk
  have hmono : Real.log ((2 * bN n).factorial : ℝ) ≤ Real.log ((2 * bN n + 1).factorial : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))
  rw [two_bN_eq] at h ⊢
  have hlog : Real.log (Mr n * 2) = Real.log (Mr n) + Real.log 2 :=
    Real.log_mul hM.ne' (by norm_num)
  rw [hlog] at h
  unfold fEnt
  nlinarith

theorem normConst_le {n : ℕ} (hn : 1 ≤ n) :
    ((normConst n : ℚ) : ℝ) ≤ Real.exp ((∑ i, (((2 * aN n i : ℕ) : ℝ) * Real.log (Mr n) +
        Mr n * fEnt (2 * alpha i) + Real.log (Mr n) + 3)) -
      5 * (((2 * bN n : ℕ) : ℝ) * Real.log (Mr n) + Mr n * fEnt 2)) := by
  have hcast : ((normConst n : ℚ) : ℝ) =
      (∏ i, ((2 * aN n i).factorial : ℝ)) / ((2 * bN n + 1).factorial : ℝ) ^ 5 := by
    simp [normConst]
  rw [hcast, Real.exp_sub, Real.exp_sum]
  apply div_le_div₀ (by positivity)
  · apply Finset.prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    calc ((2 * aN n i).factorial : ℝ) = Real.exp (Real.log ((2 * aN n i).factorial : ℝ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (log_factorial_aN_le hn i)
  · positivity
  · have h := log_factorial_bN_ge hn
    calc Real.exp (5 * (((2 * bN n : ℕ) : ℝ) * Real.log (Mr n) + Mr n * fEnt 2))
        = Real.exp (((2 * bN n : ℕ) : ℝ) * Real.log (Mr n) + Mr n * fEnt 2) ^ 5 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Real.log ((2 * bN n + 1).factorial : ℝ)) ^ 5 := by
          gcongr
      _ = ((2 * bN n + 1).factorial : ℝ) ^ 5 := by rw [Real.exp_log (by positivity)]

end Beta38.Analytic.CO
