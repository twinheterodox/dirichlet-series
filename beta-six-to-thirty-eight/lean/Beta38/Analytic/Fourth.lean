module

public import Beta38.Analytic.ContourKernel

@[expose] public section

noncomputable section
namespace Beta38.Analytic.CO
open Complex Real

def ker3 (z : ℂ) : ℂ :=
  -(π : ℂ) ^ 4 * (Complex.cos (π * z) * (5 + Complex.cos (π * z) ^ 2)) /
    Complex.sin (π * z) ^ 4

lemma hasDerivAt_ker2 {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    HasDerivAt ker2 (ker3 z) z := by
  have h := ((((hasDerivAt_cosPi z).pow 2).const_add (1 : ℂ)).const_mul
    ((π : ℂ) ^ 3)).div ((hasDerivAt_sinPi z).pow 3) (pow_ne_zero 3 hz)
  unfold ker2
  convert h using 1
  simp only [Pi.pow_apply]
  unfold ker3
  field_simp
  have hs := Complex.sin_sq_add_cos_sq (π * z)
  linear_combination (norm := ring) 2 * Complex.cos (π * z) * Complex.sin (π * z) ^ 2 * hs

lemma hasDerivAt_ker3 {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    HasDerivAt ker3 (ker4 z) z := by
  have h := (((hasDerivAt_cosPi z).mul (((hasDerivAt_cosPi z).pow 2).const_add (5 : ℂ))).const_mul
    (-(π : ℂ) ^ 4)).div ((hasDerivAt_sinPi z).pow 4) (pow_ne_zero 4 hz)
  unfold ker3
  convert h using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  unfold ker4
  field_simp
  have hs := Complex.sin_sq_add_cos_sq (π * z)
  linear_combination (norm := ring) -(5 + 3 * Complex.cos (π * z) ^ 2) * Complex.sin (π * z) ^ 3 * hs

lemma differentiableAt_ker4 {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    DifferentiableAt ℂ ker4 z := by
  unfold ker4
  refine DifferentiableAt.div ?_ ?_ (pow_ne_zero 5 hz)
  · fun_prop
  · fun_prop

lemma ker4_conj (z : ℂ) : ker4 ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ker4 z) := by
  have e : (π : ℂ) * (starRingEnd ℂ) z = (starRingEnd ℂ) ((π : ℂ) * z) := by
    rw [map_mul, Complex.conj_ofReal]
  unfold ker4
  rw [e, Complex.cos_conj, Complex.sin_conj]
  simp [map_ofNat]

lemma norm_ker3_le_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) :
    ‖ker3 z‖ ≤ 14 * π ^ 4 := by
  set s := ‖Complex.sin (π * z)‖
  set c := ‖Complex.cos (π * z)‖
  have h2 : c ^ 2 ≤ 2 * s ^ 2 := norm_cos_sq_le_of_one_le h
  have h1 : c ≤ 2 * s := by nlinarith [norm_nonneg (Complex.cos (π * z))]
  have h5 : ‖5 + Complex.cos (π * z) ^ 2‖ ≤ 7 * s ^ 2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_pow, Complex.norm_ofNat]
    change 5 + c ^ 2 ≤ _
    nlinarith
  unfold ker3
  rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
  calc π ^ 4 * (c * ‖5 + Complex.cos (π * z) ^ 2‖) ≤ π ^ 4 * (2 * s * (7 * s ^ 2)) := by gcongr
    _ ≤ 14 * π ^ 4 * s ^ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 14 * π ^ 4 * s ^ 3 by positivity)]

lemma norm_ker4_bound (z : ℂ) (h : 1 / 10 ≤ ‖Complex.sin (π * z)‖) :
    ‖ker4 z‖ * ‖Complex.sin (π * z)‖ ≤ 1000000000 := by
  set s := ‖Complex.sin (π * z)‖
  set c := ‖Complex.cos (π * z)‖
  have hs : 0 < s := by linarith
  have ht : 1 ≤ 100 * s ^ 2 := by nlinarith
  have h2 : c ^ 2 ≤ 101 * s ^ 2 := by
    have hh := BetaIrr.Analytic.abs_sinh_im_le_norm_sin (π * z)
    have h3 : Real.cos (π * z).re ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
    have h4 : Real.sinh (π * z).im ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    unfold c
    rw [norm_cos_sq]
    linarith
  have h5 : ‖5 + 18 * Complex.cos (π * z) ^ 2 + Complex.cos (π * z) ^ 4‖ ≤ 250000 * s ^ 4 := by
    refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
    change 5 + 18 * c ^ 2 + c ^ 4 ≤ _
    nlinarith [pow_le_pow_left₀ (sq_nonneg c) h2 2, pow_le_pow_left₀ (by norm_num) ht 2,
      mul_le_mul_of_nonneg_left ht (sq_nonneg s)]
  have hp : π ^ 5 ≤ 1024 := by
    calc π ^ 5 ≤ 4 ^ 5 := by have := Real.pi_le_four; gcongr
      _ = 1024 := by norm_num
  unfold ker4
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    norm_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hp h5 (norm_nonneg _) (by norm_num)) hs.le).trans ?_
  change 1024 * (250000 * s ^ 4) * s ≤ 1000000000 * s ^ 5
  nlinarith [show 0 ≤ s ^ 5 by positivity]

lemma norm_ker4_le_of_one_le {z : ℂ} (h : 1 ≤ ‖Complex.sin (π * z)‖) :
    ‖ker4 z‖ ≤ 1000000000 :=
  (le_mul_of_one_le_right (norm_nonneg _) h).trans (norm_ker4_bound z (by linarith))

end Beta38.Analytic.CO
