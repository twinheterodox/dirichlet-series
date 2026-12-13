module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/WeightKer.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Fourth

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex

theorem norm_sin_sq (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [Complex.sin_eq]; push_cast; ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq z.im
  have h2 := Real.sin_sq_add_cos_sq z.re
  linear_combination (Real.sin z.re) ^ 2 * h1 + (Real.sinh z.im) ^ 2 * h2

theorem exp_div_ten_sq_le (t : ℝ) (ht : 0 ≤ t) :
    (Real.exp t / 10) ^ 2 ≤ Real.cos (6 * t) ^ 2 + Real.sinh t ^ 2 := by
  rcases le_or_gt t (1 / 8) with h | h
  · have hc : 1 - (6 * t) ^ 2 / 2 ≤ Real.cos (6 * t) := Real.one_sub_sq_div_two_le_cos
    have hc' : (1 / 2 : ℝ) ≤ Real.cos (6 * t) := by nlinarith
    have he : Real.exp t ≤ 3 := by
      calc Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
    have he0 := Real.exp_pos t
    nlinarith [sq_nonneg (Real.sinh t)]
  · set E := Real.exp t with hE
    have hE0 : 0 < E := Real.exp_pos t
    have hinv : Real.exp (-t) * E = 1 := by rw [hE, ← Real.exp_add]; simp
    have h2 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have h2' : Real.exp (2 * t) = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; ring_nf
    have hsinh : Real.sinh t = (E - Real.exp (-t)) / 2 := by rw [Real.sinh_eq]
    have hEi : 0 < Real.exp (-t) := Real.exp_pos _
    have hs : E / 10 ≤ Real.sinh t := by
      rw [hsinh]
      nlinarith
    have hs0 : 0 ≤ E / 10 := by positivity
    nlinarith [sq_nonneg (Real.cos (6 * t)), mul_le_mul hs hs hs0 (by linarith)]

theorem pi_gam_re (n : ℕ) (y : ℝ) :
    ((Real.pi : ℂ) * gam n y).re =
      (6 * (Real.pi * Mr n * y) + Real.pi / 2) + ((500 * n : ℕ) : ℝ) * (2 * Real.pi) := by
  simp [gam, zPt, eta, Mr]
  ring

theorem pi_gam_im (n : ℕ) (y : ℝ) :
    ((Real.pi : ℂ) * gam n y).im = Real.pi * Mr n * y := by
  simp [gam, zPt, eta, Mr]
  ring

theorem norm_sin_pi_gam_sq (n : ℕ) (y : ℝ) :
    ‖Complex.sin (Real.pi * gam n y)‖ ^ 2 =
      Real.cos (6 * (Real.pi * Mr n * y)) ^ 2 + Real.sinh (Real.pi * Mr n * y) ^ 2 := by
  rw [norm_sin_sq, pi_gam_re, pi_gam_im, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]

theorem Mr_nonneg (n : ℕ) : 0 ≤ Mr n := by unfold Mr; positivity

theorem norm_ker4_gam_le (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ‖ker4 (gam n y)‖ ≤ 10000000000 * Real.exp (-(Real.pi * Mr n * y)) := by
  set t := Real.pi * Mr n * y with ht
  have ht0 : 0 ≤ t := by have := Mr_nonneg n; positivity
  set s := ‖Complex.sin (Real.pi * gam n y)‖ with hs
  have hs2 : (Real.exp t / 10) ^ 2 ≤ s ^ 2 := by
    rw [hs, norm_sin_pi_gam_sq]; exact exp_div_ten_sq_le t ht0
  have hs0 : 0 ≤ s := norm_nonneg _
  have hst : Real.exp t / 10 ≤ s :=
    (pow_le_pow_iff_left₀ (by positivity) hs0 (by norm_num)).mp hs2
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht0
  have hs1 : 1 / 10 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hu : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hu0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hsu : 1 / 10 ≤ s * Real.exp (-t) := by
    have := mul_le_mul_of_nonneg_right hst hu0.le
    nlinarith
  have hk := norm_ker4_bound (gam n y) hs1
  apply le_of_mul_le_mul_right _ hspos
  refine hk.trans ?_
  change (1000000000 : ℝ) ≤ 10000000000 * Real.exp (-t) * s
  nlinarith

end Beta38.Analytic.CO
