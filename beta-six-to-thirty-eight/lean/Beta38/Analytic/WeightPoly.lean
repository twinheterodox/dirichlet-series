module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/WeightPoly.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.WeightLog

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Real Set MeasureTheory Polynomial

theorem bN_eq_Mr (n : ℕ) : (bN n : ℝ) = Mr n := by simp [bN, Mr]

theorem two_le_Mr {n : ℕ} (hn : 1 ≤ n) : 2 ≤ Mr n := by
  unfold Mr; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem norm_Dpoly_gam_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    ‖(Dpoly (bN n) : ℂ[X]).eval (gam n y)‖ ≤
      Real.exp ((2 * Mr n + 1) * Real.log (Mr n) + Mr n * (∫ x in (-1 : ℝ)..1, flog y x) +
        Real.log (2 * Mr n) / 2 + 1 / 2 + 3 / 2 * Real.log (‖zPt y‖ + 2)) := by
  have hM := Mr_pos hn
  have hMc : (Mr n : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hbM := bN_eq_Mr n
  have hfac : ∀ j : ℤ, gam n y + ((j : ℤ) : ℂ) =
      (Mr n : ℂ) * (zPt y + ((((j : ℝ) + 1 / 2) / Mr n : ℝ) : ℂ)) := by
    intro j; unfold gam; push_cast; field_simp; ring
  have hterm : ∀ j ∈ Finset.Icc (-(bN n : ℤ)) (bN n), ‖gam n y + ((j : ℤ) : ℂ)‖ =
      Real.exp (Real.log (Mr n) + flog y (((j : ℝ) + 1 / 2) / Mr n)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj' : -(bN n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hx : -1 < ((j : ℝ) + 1 / 2) / Mr n := by
      rw [lt_div_iff₀ hM]; linarith
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, Real.exp_add,
      Real.exp_log hM]
    unfold flog
    rw [Real.exp_log (norm_zPt_add_pos hy hx)]
  simp only [Dpoly, eval_prod, eval_add, eval_X, eval_C]
  rw [norm_prod, Finset.prod_congr rfl hterm, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc (-(bN n : ℤ)) (bN n)).card : ℝ) = 2 * Mr n + 1 := by
    rw [Int.card_Icc]
    have : ((bN n : ℤ) + 1 - -(bN n : ℤ)).toNat = 2 * bN n + 1 := by omega
    rw [this]; push_cast; rw [hbM]
  rw [hcard]
  have := sum_flog_num_le hy (bN n) (Mr n) hbM (two_le_Mr hn)
  linarith

theorem norm_Dhpoly_gam_ge {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) (a : ℕ) (ha : (a : ℝ) < Mr n) :
    Real.exp (2 * a * Real.log (Mr n) +
        Mr n * ∫ x in (-((a : ℝ) / Mr n))..((a : ℝ) / Mr n), flog y x) ≤
      ‖(Dhpoly a : ℂ[X]).eval (gam n y)‖ := by
  have hM := Mr_pos hn
  have hMc : (Mr n : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hfac : ∀ k : ℕ, gam n y ^ 2 - ((k : ℂ) + 1 / 2) ^ 2 =
      ((Mr n : ℂ) * (zPt y + ((-(k : ℝ) / Mr n : ℝ) : ℂ))) *
        ((Mr n : ℂ) * (zPt y + ((((k : ℝ) + 1) / Mr n : ℝ) : ℂ))) := by
    intro k; unfold gam; push_cast; field_simp; ring
  have hterm : ∀ k ∈ Finset.range a, ‖gam n y ^ 2 - ((k : ℂ) + 1 / 2) ^ 2‖ =
      Real.exp (2 * Real.log (Mr n) + (flog y (-(k : ℝ) / Mr n) + flog y (((k : ℝ) + 1) / Mr n))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : (k : ℝ) < Mr n := by
      have : (k : ℝ) < a := by exact_mod_cast hk
      linarith
    have hx1 : -1 < -(k : ℝ) / Mr n := by rw [lt_div_iff₀ hM]; linarith
    have hx2 : -1 < ((k : ℝ) + 1) / Mr n := by
      have : 0 < ((k : ℝ) + 1) / Mr n := by positivity
      linarith
    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    rw [show 2 * Real.log (Mr n) + (flog y (-(k : ℝ) / Mr n) + flog y (((k : ℝ) + 1) / Mr n)) =
      (Real.log (Mr n) + flog y (-(k : ℝ) / Mr n)) + (Real.log (Mr n) +
        flog y (((k : ℝ) + 1) / Mr n)) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hM]
    unfold flog
    rw [Real.exp_log (norm_zPt_add_pos hy hx1), Real.exp_log (norm_zPt_add_pos hy hx2)]
  simp only [Dhpoly, eval_prod, eval_sub, eval_pow, eval_X, eval_C]
  rw [norm_prod, Finset.prod_congr rfl hterm, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have := integral_flog_den_le hy a (Mr n) hM ha
  linarith

end Beta38.Analytic.CO
