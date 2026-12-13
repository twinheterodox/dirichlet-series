module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/ContourKernel.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CoreOutline
public import Beta38.Library.Analytic.Contour
public import Beta38.Library.Analytic.Deformation

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Real MeasureTheory Set Filter Topology Metric
open BetaIrr.Analytic (cscPi)

lemma norm_cos_sq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have e : Complex.cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ)
      - ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [Complex.cos_eq]; push_cast; ring
  rw [Complex.sq_norm, Complex.normSq_apply, e]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq z.im
  have h2 := Real.sin_sq_add_cos_sq z.re
  linear_combination (Real.cos z.re ^ 2) * h1 + (Real.sinh z.im ^ 2) * h2

lemma norm_cos_sq_le_of_one_le {w : ℂ} (h : 1 ≤ ‖Complex.sin w‖) :
    ‖Complex.cos w‖ ^ 2 ≤ 2 * ‖Complex.sin w‖ ^ 2 := by
  rw [norm_cos_sq]
  have h1 := BetaIrr.Analytic.abs_sinh_im_le_norm_sin w
  have h2 : Real.sinh w.im ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : Real.cos w.re ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
  nlinarith

def kd (z : ℂ) : ℂ := -(π : ℂ) ^ 2 * Complex.cos (π * z) / Complex.sin (π * z) ^ 2

lemma hasDerivAt_sinPi (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.sin (π * w)) (Complex.cos (π * z) * π) z := by
  have := ((hasDerivAt_id z).const_mul (π : ℂ)).csin
  simpa using this

lemma hasDerivAt_cosPi (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cos (π * w)) (-Complex.sin (π * z) * π) z := by
  have := ((hasDerivAt_id z).const_mul (π : ℂ)).ccos
  simpa using this

lemma hasDerivAt_cscPi {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    HasDerivAt cscPi (kd z) z := by
  have h := (hasDerivAt_const z (π : ℂ)).div (hasDerivAt_sinPi z) hz
  convert h using 1
  · funext w; simp [cscPi]
  · unfold kd
    field_simp
    ring

lemma hasDerivAt_kd {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    HasDerivAt kd (ker2 z) z := by
  have h := ((hasDerivAt_cosPi z).const_mul (-(π : ℂ) ^ 2)).div ((hasDerivAt_sinPi z).pow 2)
    (pow_ne_zero 2 hz)
  have e : kd = fun w => -(π : ℂ) ^ 2 * Complex.cos (π * w) / Complex.sin (π * w) ^ 2 := rfl
  rw [e]
  convert h using 1
  simp only [Pi.pow_apply]
  unfold ker2
  have hs := Complex.sin_sq_add_cos_sq (π * z)
  rw [show (1 + Complex.cos (π * z) ^ 2) = Complex.sin (π * z) ^ 2 + 2 * Complex.cos (π * z) ^ 2 by
    linear_combination (-1 : ℂ) * hs]
  field_simp
  ring

lemma differentiableAt_kd {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) : DifferentiableAt ℂ kd z :=
  (hasDerivAt_kd hz).differentiableAt

lemma differentiableAt_ker2 {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    DifferentiableAt ℂ ker2 z := by
  unfold ker2
  refine DifferentiableAt.div ?_ ?_ (pow_ne_zero 3 hz)
  · exact (differentiableAt_const _).mul
      ((differentiableAt_const _).add ((hasDerivAt_cosPi z).differentiableAt.pow 2))
  · exact (hasDerivAt_sinPi z).differentiableAt.pow 3

lemma norm_cscPi_le_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) : ‖cscPi z‖ ≤ π := by
  unfold cscPi
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact div_le_self Real.pi_pos.le h

lemma norm_kd_le_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) : ‖kd z‖ ≤ 2 * π ^ 2 := by
  have hc := norm_cos_sq_le_of_one_le h
  set s := ‖Complex.sin (π * z)‖
  set k := ‖Complex.cos (π * z)‖
  have hk : k ≤ 2 * s := by
    have hk0 : 0 ≤ k := norm_nonneg _
    nlinarith
  unfold kd
  rw [norm_div, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ (by positivity)]
  have hp : 0 < π ^ 2 := by positivity
  change π ^ 2 * k ≤ 2 * π ^ 2 * s ^ 2
  have : π ^ 2 * k ≤ π ^ 2 * (2 * s) := mul_le_mul_of_nonneg_left hk hp.le
  have h5 : s ≤ s ^ 2 := by nlinarith
  have h6 : π ^ 2 * (2 * s) ≤ 2 * π ^ 2 * s ^ 2 := by nlinarith
  linarith

lemma norm_ker2_le_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) :
    ‖ker2 z‖ ≤ 3 * π ^ 3 := by
  have hc := norm_cos_sq_le_of_one_le h
  set s := ‖Complex.sin (π * z)‖
  unfold ker2
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ (by positivity)]
  have h1 : ‖1 + Complex.cos (π * z) ^ 2‖ ≤ 3 * s ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith
  have hp : 0 < π ^ 3 := by positivity
  have h2 : π ^ 3 * ‖1 + Complex.cos (π * z) ^ 2‖ ≤ π ^ 3 * (3 * s ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : s ^ 2 ≤ s ^ 3 := by nlinarith
  nlinarith

lemma one_le_norm_sin_of_re {z : ℂ} (N : ℕ) (h : z.re = (N : ℝ) + 1 / 2) :
    1 ≤ ‖Complex.sin (π * z)‖ := by
  have e : z = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [h]
  rw [e]
  exact BetaIrr.Analytic.one_le_norm_sin_pi_half N z.im

lemma one_le_norm_sin_of_im {z : ℂ} (h : 1 ≤ z.im) : 1 ≤ ‖Complex.sin (π * z)‖ := by
  have h1 := BetaIrr.Analytic.abs_sinh_im_le_norm_sin (π * z)
  have him : ((π : ℂ) * z).im = π * z.im := by simp
  rw [him] at h1
  have hpos : 0 ≤ π * z.im := by have := Real.pi_pos; positivity
  have h2 : π * z.im ≤ Real.sinh (π * z.im) := Real.self_le_sinh_iff.2 hpos
  rw [abs_of_nonneg (by linarith)] at h1
  have h3 : 1 ≤ π * z.im := by nlinarith [Real.pi_gt_three]
  linarith

lemma sin_pi_ne_zero_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) :
    Complex.sin (π * z) ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; linarith

lemma ker2_conj (z : ℂ) : ker2 ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ker2 z) := by
  have e : (π : ℂ) * (starRingEnd ℂ) z = (starRingEnd ℂ) ((π : ℂ) * z) := by
    rw [map_mul, Complex.conj_ofReal]
  unfold ker2
  rw [e, Complex.cos_conj, Complex.sin_conj]
  simp only [map_div₀, map_mul, map_pow, map_add, map_one, Complex.conj_ofReal]

lemma csin_add_nat_mul_pi (x : ℂ) (m : ℕ) :
    Complex.sin (x + m * π) = (-1) ^ m * Complex.sin x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k + 1 : ℕ) : ℂ) * π = (x + k * π) + π by push_cast; ring, Complex.sin_add_pi,
      ih]
    ring

lemma cscPi_sub_nat (z : ℂ) (m : ℕ) : cscPi (z - m) = (-1) ^ m * cscPi z := by
  unfold cscPi
  have e : (π : ℂ) * z = (π * (z - m)) + m * π := by ring
  rw [e, csin_add_nat_mul_pi]
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  by_cases hs : Complex.sin (π * (z - m)) = 0
  · simp [hs]
  · field_simp

end Beta38.Analytic.CO
