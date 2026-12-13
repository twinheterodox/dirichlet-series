module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Tail.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Checker

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real MeasureTheory intervalIntegral
open Beta38.Analytic

lemma sum_alpha_val : ∑ i, alpha i = 17979 / 1000 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, alpha, profileA]
  norm_num

lemma norm_zPt_ge (y : ℝ) : 1 + 6 * y ≤ ‖zPt y‖ := by
  have := Complex.re_le_norm (zPt y)
  rwa [zPt_re] at this

lemma lg_le_tail {y x : ℝ} (hy : 0 < y) (hx : |x| ≤ 1) (hx' : -1 ≤ x) :
    lg y x ≤ Real.log (‖zPt y‖ + 1) := by
  unfold lg
  have hre : 0 < (zPt y + (x : ℂ)).re := by simp [zPt_re]; linarith
  have hpos : 0 < ‖zPt y + (x : ℂ)‖ := lt_of_lt_of_le hre (Complex.re_le_norm _)
  apply Real.log_le_log hpos
  calc ‖zPt y + (x : ℂ)‖ ≤ ‖zPt y‖ + ‖(x : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖zPt y‖ + 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith

lemma lg_ge_tail {y x : ℝ} (hy : 4 ≤ y) (hx : |x| ≤ 1) :
    Real.log (‖zPt y‖ - 1) ≤ lg y x := by
  unfold lg
  have hρ := norm_zPt_ge y
  have h1 : ‖zPt y‖ - 1 ≤ ‖zPt y + (x : ℂ)‖ := by
    have := norm_sub_norm_le (zPt y + (x : ℂ)) (-(x : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
    have h2 : ‖zPt y + (x : ℂ) - -(x : ℂ)‖ = ‖zPt y + 2 * (x : ℂ)‖ := by ring_nf
    -- direct triangle inequality instead
    have h3 : ‖zPt y‖ ≤ ‖zPt y + (x : ℂ)‖ + ‖(x : ℂ)‖ := by
      have := norm_sub_le (zPt y + (x : ℂ)) (x : ℂ)
      simpa using this
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  exact Real.log_le_log (by linarith) h1

lemma Iint_one_le {y : ℝ} (hy : 4 ≤ y) : Iint 1 y ≤ 2 * Real.log (‖zPt y‖ + 1) := by
  unfold Iint
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(1 : ℝ)) ≤ 1)
    (lg_intervalIntegrable (by linarith) _ _) (intervalIntegrable_const)
    (fun x hx => lg_le_tail (by linarith) (abs_le.2 ⟨hx.1, hx.2⟩) hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma Iint_alpha_ge {y a : ℝ} (hy : 4 ≤ y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    2 * a * Real.log (‖zPt y‖ - 1) ≤ Iint a y := by
  unfold Iint
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ a)
    (intervalIntegrable_const) (lg_intervalIntegrable (by linarith) _ _)
    (fun x hx => lg_ge_tail hy (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem tail_bound {ι : Type} [Fintype ι] (ξ : ι → ℂ) (w : ι → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hξ : ∀ l, ‖ξ l‖ ≤ R) (hw : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1) {s y : ℝ} (hs : 0 ≤ s)
    (hsC : s ≤ Cc) (hy : 4 ≤ y) :
    Gfun y - Real.pi * y + s * potential ξ w (zPt y ^ 2) ≤
      Sconst + 10 / 25 + 2 * (17979 / 1000) / 24 + 2 * Cc * R / 625 - Real.pi * 4 - 4 := by
  set ρ := ‖zPt y‖
  have hρ : 25 ≤ ρ := by have := norm_zPt_ge y; linarith
  have hρpos : 0 < ρ := by linarith
  -- Gfun
  have hG : Gfun y ≤ Sconst + 10 * Real.log (ρ + 1) - 2 * (17979 / 1000) * Real.log (ρ - 1) := by
    have hGe : Gfun y = Sconst + 5 * Iint 1 y - ∑ i, Iint (alpha i) y := rfl
    rw [hGe]
    have h1 := Iint_one_le hy
    have h2 : ∑ i, 2 * alpha i * Real.log (ρ - 1) ≤ ∑ i, Iint (alpha i) y :=
      Finset.sum_le_sum fun i _ => Iint_alpha_ge hy (alpha_nonneg i) (alpha_le_one i)
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_alpha_val] at h2
    linarith
  -- potential
  have hP : potential ξ w (zPt y ^ 2) ≤ 2 * Real.log (ρ ^ 2 + R) := by
    unfold potential
    have hZ : ‖zPt y ^ 2‖ = ρ ^ 2 := by rw [norm_pow]
    have hb : ∀ η : ℂ, ‖η‖ ≤ R → Real.log (max ‖zPt y ^ 2 - η‖ delta) ≤ Real.log (ρ ^ 2 + R) := by
      intro η hη
      apply Real.log_le_log (lt_of_lt_of_le (by norm_num [delta]) (le_max_right _ _))
      apply max_le
      · calc ‖zPt y ^ 2 - η‖ ≤ ‖zPt y ^ 2‖ + ‖η‖ := norm_sub_le _ _
          _ ≤ ρ ^ 2 + R := by rw [hZ]; linarith
      · unfold delta; nlinarith
    calc ∑ l, w l * (Real.log (max ‖zPt y ^ 2 - ξ l‖ delta) +
          Real.log (max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta))
        ≤ ∑ l, w l * (2 * Real.log (ρ ^ 2 + R)) := by
          apply Finset.sum_le_sum; intro l _
          apply mul_le_mul_of_nonneg_left _ (hw l)
          have h1 := hb (ξ l) (hξ l)
          have h2 := hb ((starRingEnd ℂ) (ξ l)) (by rw [Complex.norm_conj]; exact hξ l)
          linarith
      _ = 2 * Real.log (ρ ^ 2 + R) := by rw [← Finset.sum_mul, hw1, one_mul]
  -- elementary log bounds
  have hl1 : Real.log (ρ + 1) ≤ Real.log ρ + 1 / 25 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (ρ + 1) / ρ by positivity)
    rw [Real.log_div (by positivity) hρpos.ne'] at this
    have e : (ρ + 1) / ρ - 1 = 1 / ρ := by rw [div_sub_one hρpos.ne']; ring_nf
    have : 1 / ρ ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hρ
    linarith
  have hl2 : Real.log ρ - 1 / 24 ≤ Real.log (ρ - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < ρ / (ρ - 1) by
      have : 0 < ρ - 1 := by linarith
      positivity)
    rw [Real.log_div hρpos.ne' (by linarith)] at this
    have e : ρ / (ρ - 1) - 1 = 1 / (ρ - 1) := by rw [div_sub_one (by linarith)]; ring_nf
    have : 1 / (ρ - 1) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hl3 : Real.log (ρ ^ 2 + R) ≤ 2 * Real.log ρ + R / 625 := by
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have := Real.log_le_sub_one_of_pos (show 0 < (ρ ^ 2 + R) / ρ ^ 2 by positivity)
    rw [Real.log_div (by positivity) hρ2.ne', Real.log_pow] at this
    have e : (ρ ^ 2 + R) / ρ ^ 2 - 1 = R / ρ ^ 2 := by rw [div_sub_one hρ2.ne']; ring_nf
    have : R / ρ ^ 2 ≤ R / 625 := div_le_div_of_nonneg_left hR (by norm_num) (by nlinarith)
    linarith
  have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
  have hC : Cc = 47 / 10 := rfl
  have hcoef : 10 - 2 * (17979 / 1000) + 4 * s ≤ -4 := by rw [hC] at hsC; linarith
  have hsP := mul_le_mul_of_nonneg_left hP hs
  have hpiy : Real.pi * 4 ≤ Real.pi * y := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
  have hsR : s * R ≤ Cc * R := mul_le_mul_of_nonneg_right hsC hR
  have hl : 1 ≤ Real.log ρ := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  nlinarith [mul_le_mul_of_nonneg_right hcoef hlogρ]

end Beta38.Analytic.CE
