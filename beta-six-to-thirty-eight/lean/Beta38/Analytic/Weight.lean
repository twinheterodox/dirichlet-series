module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Weight.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.WeightKer
public import Beta38.Analytic.WeightPoly

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Real Set MeasureTheory Polynomial

theorem aN_div_Mr {n : ℕ} (hn : 1 ≤ n) (i : Fin 34) : (aN n i : ℝ) / Mr n = alpha i := by
  have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  simp only [aN, Mr, alpha]; push_cast; field_simp

theorem aN_lt_Mr {n : ℕ} (hn : 1 ≤ n) (i : Fin 34) : (aN n i : ℝ) < Mr n := by
  have hM := Mr_pos hn
  have h := aN_div_Mr hn i
  rw [div_eq_iff hM.ne'] at h
  rw [h]
  have := alpha_lt_one i
  nlinarith

theorem norm_wC_gam_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    ‖wC n (gam n y)‖ ≤ Real.exp (Mr n * Gfun y + 42 * Real.log (Mr n) + 107 +
      15 / 2 * Real.log (‖zPt y‖ + 2)) := by
  have hM := Mr_pos hn
  set L := Real.log (Mr n) with hL
  set c := Real.log (‖zPt y‖ + 2) with hc
  set I1 := ∫ x in (-1 : ℝ)..1, flog y x with hI1
  set Iα : Fin 34 → ℝ := fun i => ∫ x in (-alpha i)..(alpha i), flog y x with hIα
  have hN0 : (0 : ℝ) ≤ ((normConst n : ℚ) : ℝ) := by
    apply Rat.cast_nonneg.mpr; unfold normConst; positivity
  have hNle := normConst_le hn
  have hD := norm_Dpoly_gam_le hn hy
  have hDh : ∀ i, Real.exp (2 * (aN n i : ℝ) * L + Mr n * Iα i) ≤
      ‖(Dhpoly (aN n i) : ℂ[X]).eval (gam n y)‖ := by
    intro i
    have h := norm_Dhpoly_gam_ge hn hy (aN n i) (aN_lt_Mr hn i)
    rw [aN_div_Mr hn i] at h
    exact h
  unfold wC
  simp only [numPoly, denPoly, eval_pow, eval_prod]
  rw [norm_mul, norm_div, norm_pow, norm_prod]
  have hcast : ((normConst n : ℚ) : ℂ) = (((normConst n : ℚ) : ℝ) : ℂ) :=
    (Complex.ofReal_ratCast _).symm
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0, ← mul_div_assoc]
  have hstep : ((normConst n : ℚ) : ℝ) * ‖(Dpoly (bN n) : ℂ[X]).eval (gam n y)‖ ^ 5 /
      ∏ i, ‖(Dhpoly (aN n i) : ℂ[X]).eval (gam n y)‖ ≤
      Real.exp ((∑ i, (((2 * aN n i : ℕ) : ℝ) * L + Mr n * fEnt (2 * alpha i) + L + 3)) -
          5 * (((2 * bN n : ℕ) : ℝ) * L + Mr n * fEnt 2)) *
        Real.exp ((2 * Mr n + 1) * L + Mr n * I1 + Real.log (2 * Mr n) / 2 + 1 / 2 + 3 / 2 * c) ^ 5 /
        ∏ i, Real.exp (2 * (aN n i : ℝ) * L + Mr n * Iα i) := by
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul hNle (pow_le_pow_left₀ (norm_nonneg _) hD 5) (by positivity) (by positivity)
    · positivity
    · exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hDh i)
  refine hstep.trans ?_
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hG : Gfun y = Sconst + 5 * I1 - ∑ i, Iα i := rfl
  have hlog2 : Real.log (2 * Mr n) ≤ 1 + L := by
    rw [Real.log_mul (by norm_num) hM.ne']
    have := Real.log_two_lt_d9; linarith
  have hbM := bN_eq_Mr n
  have e : ((∑ i, (((2 * aN n i : ℕ) : ℝ) * L + Mr n * fEnt (2 * alpha i) + L + 3)) -
          5 * (((2 * bN n : ℕ) : ℝ) * L + Mr n * fEnt 2)) +
        ((5 : ℕ) : ℝ) * ((2 * Mr n + 1) * L + Mr n * I1 + Real.log (2 * Mr n) / 2 + 1 / 2 + 3 / 2 * c) -
        ∑ i, (2 * (aN n i : ℝ) * L + Mr n * Iα i) =
      Mr n * Gfun y + 39 * L + 102 + 5 * (Real.log (2 * Mr n) / 2 + 1 / 2 + 3 / 2 * c) := by
    rw [hG]; unfold Sconst
    push_cast
    rw [hbM]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e]
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [two_le_Mr hn])
  linarith

theorem norm_eta_add_I_le : ‖(eta : ℂ) + Complex.I‖ ≤ 7 := by
  calc ‖(eta : ℂ) + Complex.I‖ ≤ ‖(eta : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
    _ = 7 := by
      rw [Complex.norm_real, Complex.norm_I, eta, Real.norm_eq_abs]; norm_num

theorem norm_zPt_le {y : ℝ} (hy : 0 ≤ y) : ‖zPt y‖ ≤ 1 + 7 * y := by
  unfold zPt
  calc ‖(1 : ℂ) + ((eta : ℂ) + Complex.I) * (y : ℂ)‖ ≤
        ‖(1 : ℂ)‖ + ‖(eta : ℂ) + Complex.I‖ * ‖(y : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ 1 + 7 * y := by
        rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
        have := norm_eta_add_I_le
        nlinarith

theorem densBound : DensBoundStmt := by
  refine ⟨20000000000, by norm_num, fun n hn y hy => ?_⟩
  have hM := Mr_pos hn
  set L := Real.log (Mr n) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [two_le_Mr hn])
  have hy0 : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  have hW := norm_wC_gam_le hn hy
  have hK := norm_ker4_gam_le n y hy
  have hC : ‖(Mr n : ℂ) * ((eta : ℂ) + Complex.I)‖ ≤ 7 * Mr n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    have := norm_eta_add_I_le
    nlinarith
  -- `c ≤ log 7 + log (2 + y)`
  have hc : Real.log (‖zPt y‖ + 2) ≤ Real.log 7 + Real.log (2 + y) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by positivity)
    have := norm_zPt_le hy; linarith
  have h7 : Real.log 7 ≤ 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hK0 : Real.log 10000000000 ≤ 10000000000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  unfold dens
  rw [norm_mul, norm_mul]
  have hprod : ‖wC n (gam n y)‖ * ‖ker4 (gam n y)‖ * ‖(Mr n : ℂ) * ((eta : ℂ) + Complex.I)‖ ≤
      Real.exp (Mr n * Gfun y + 42 * L + 107 + 15 / 2 * Real.log (‖zPt y‖ + 2)) *
        (10000000000 * Real.exp (-(Real.pi * Mr n * y))) * (7 * Mr n) := by
    apply mul_le_mul (mul_le_mul hW hK (norm_nonneg _) (by positivity)) hC (norm_nonneg _)
      (by positivity)
  refine hprod.trans ?_
  have hrw : Real.exp (Mr n * Gfun y + 42 * L + 107 + 15 / 2 * Real.log (‖zPt y‖ + 2)) *
        (10000000000 * Real.exp (-(Real.pi * Mr n * y))) * (7 * Mr n) =
      Real.exp ((Mr n * Gfun y + 42 * L + 107 + 15 / 2 * Real.log (‖zPt y‖ + 2)) +
        Real.log 10000000000 + (-(Real.pi * Mr n * y)) + Real.log 7 + L) := by
    set X := Mr n * Gfun y + 42 * L + 107 + 15 / 2 * Real.log (‖zPt y‖ + 2) with hX
    have e1 : Real.exp (Real.log 10000000000) = 10000000000 := Real.exp_log (by norm_num)
    have e2 : Real.exp (Real.log 7) = 7 := Real.exp_log (by norm_num)
    have e3 : Real.exp L = Mr n := Real.exp_log hM
    rw [Real.exp_add (X + Real.log 10000000000 + -(Real.pi * Mr n * y) + Real.log 7) L,
      Real.exp_add (X + Real.log 10000000000 + -(Real.pi * Mr n * y)) (Real.log 7),
      Real.exp_add (X + Real.log 10000000000), Real.exp_add X, e1, e2, e3]
    ring
  rw [hrw]
  apply Real.exp_le_exp.mpr
  have e : Mr n * (Gfun y - Real.pi * y) = Mr n * Gfun y - Real.pi * Mr n * y := by ring
  rw [e]
  nlinarith

end Beta38.Analytic.CO
