module

public import EvenBeta.HalfShift
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Integral representation for the half-integer series in Section 3.
The Laplace variable gives the kernel `exp (-t / 2) / (1 - z exp (-t))`.
The real restriction is sufficient to identify the beta values and the
derivatives at the evaluation point. -/

namespace EvenBeta

open MeasureTheory Set

private noncomputable abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)

private noncomputable def laplaceWeight (s : ℕ) (r t : ℝ) : ℝ :=
  t ^ s * Real.exp (-(r * t)) / (s.factorial : ℝ)

private theorem laplaceWeight_nonneg (s : ℕ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ laplaceWeight s r t := by unfold laplaceWeight; positivity

private theorem laplaceWeight_integrable (s : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (laplaceWeight s r) positiveMeasure := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (s : ℝ)) (b := r)
    (by have := Nat.cast_nonneg (α := ℝ) s; linarith) zero_lt_one hr
  have hi : Integrable (fun t : ℝ ↦ t ^ s * Real.exp (-(r * t))) positiveMeasure := by
    simpa only [IntegrableOn, Real.rpow_natCast, Real.rpow_one, neg_mul] using h
  change Integrable (fun t ↦ t ^ s * Real.exp (-(r * t)) / (s.factorial : ℝ)) positiveMeasure
  simpa only [div_eq_mul_inv] using hi.mul_const ((s.factorial : ℝ)⁻¹)

private theorem integral_laplaceWeight (s : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t, laplaceWeight s r t ∂positiveMeasure = 1 / r ^ (s + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (s : ℝ) + 1) (by positivity) hr
  have hpow : (1 / r) ^ ((s : ℝ) + 1) = (1 / r) ^ (s + 1 : ℕ) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  simp only [add_sub_cancel_right, Real.rpow_natCast, hpow, Real.Gamma_nat_eq_factorial,
    div_pow, one_pow] at h
  rw [show (fun t ↦ laplaceWeight s r t) =
      (fun t : ℝ ↦ t ^ s * Real.exp (-(r * t)) / (s.factorial : ℝ)) from rfl,
    integral_div, h, mul_div_cancel_right₀ _ (by positivity)]

/-- The half-integer generating function of order `s+1`, with its
Laplace integral continuation to the negative real axis. -/
@[no_expose] noncomputable def phi (s : ℕ) (z : ℝ) : ℝ :=
  ∫ t, laplaceWeight s (1 / 2) t / (1 - z * Real.exp (-t)) ∂positiveMeasure

private theorem laplace_summand_eq (s m : ℕ) (z t : ℝ) :
    laplaceWeight s (1 / 2) t * (z * Real.exp (-t)) ^ m =
      z ^ m * laplaceWeight s ((m : ℝ) + 1 / 2) t := by
  rw [mul_pow, ← Real.exp_nat_mul]
  unfold laplaceWeight
  have he : Real.exp (-((1 / 2 : ℝ) * t)) * Real.exp ((m : ℝ) * -t) =
      Real.exp (-(((m : ℝ) + 1 / 2) * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [show t ^ s * Real.exp (-((1 / 2 : ℝ) * t)) / (s.factorial : ℝ) *
      (z ^ m * Real.exp ((m : ℝ) * -t)) = z ^ m * (t ^ s *
        (Real.exp (-((1 / 2 : ℝ) * t)) * Real.exp ((m : ℝ) * -t)) / (s.factorial : ℝ)) by ring,
    he]

private theorem summable_halfShift (s : ℕ) (hs : 0 < s) :
    Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1 / 2) ^ (s + 1)) := by
  have h : Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) ^ (s + 1))) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega))
  have h' := h.mul_left ((2 : ℝ) ^ (s + 1))
  apply h'.of_norm_bounded
  intro m
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, ← div_pow]
  have hle : (1 : ℝ) / ((m : ℝ) + 1 / 2) ≤ 2 / ((m + 1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ = (1 / ((m : ℝ) + 1 / 2)) ^ (s + 1) := by rw [div_pow, one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1 / 2)) hle _

/-- At the negative endpoint, and throughout the closed unit interval
where the original series converges absolutely, the integral equals its
half-integer series. The endpoint 1 is excluded from the pointwise
geometric argument only at (t=0), which lies outside the measure domain. -/
theorem hasSum_phi_of_abs_le_one (s : ℕ) (hs : 0 < s) {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun m : ℕ ↦ z ^ m / ((m : ℝ) + 1 / 2) ^ (s + 1)) (phi s z) := by
  let F (m : ℕ) (t : ℝ) := laplaceWeight s (1 / 2) t * (z * Real.exp (-t)) ^ m
  have hF (m : ℕ) : F m = fun t ↦ z ^ m * laplaceWeight s ((m : ℝ) + 1 / 2) t :=
    funext (laplace_summand_eq s m z)
  have hi (m : ℕ) : Integrable (F m) positiveMeasure := by
    rw [hF]
    exact (laplaceWeight_integrable s (by positivity)).const_mul _
  have hf (m : ℕ) : ∫ t, F m t ∂positiveMeasure = z ^ m / ((m : ℝ) + 1 / 2) ^ (s + 1) := by
    rw [hF, integral_const_mul, integral_laplaceWeight s (by positivity), mul_one_div]
  have hn (m : ℕ) : ∫ t, ‖F m t‖ ∂positiveMeasure =
      |z| ^ m / ((m : ℝ) + 1 / 2) ^ (s + 1) := by
    rw [hF]
    calc
      _ = ∫ t, |z| ^ m * laplaceWeight s ((m : ℝ) + 1 / 2) t ∂positiveMeasure := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change ‖z ^ m * laplaceWeight s ((m : ℝ) + 1 / 2) t‖ =
          |z| ^ m * laplaceWeight s ((m : ℝ) + 1 / 2) t
        rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg
          (laplaceWeight_nonneg _ _ (le_of_lt ht))]
      _ = _ := by rw [integral_const_mul, integral_laplaceWeight s (by positivity), mul_one_div]
  have hsum : Summable (fun m ↦ ∫ t, ‖F m t‖ ∂positiveMeasure) := by
    apply (summable_halfShift s hs).of_norm_bounded
    intro m
    rw [hn, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hz) (by positivity)
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  have he : (∫ t, (∑' m, F m t) ∂positiveMeasure) = phi s z := by
    unfold phi
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have he : ‖z * Real.exp (-t)‖ < 1 := by
      rw [norm_mul, Real.norm_eq_abs z, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)).trans_lt
        (by rw [one_mul, Real.exp_lt_one_iff]; linarith)
    simpa only [F, div_eq_mul_inv, one_mul] using
      (((hasSum_geometric_of_norm_lt_one he).mul_left (laplaceWeight s (1 / 2) t)).tsum_eq)
  simpa only [hf, he] using h

theorem phi_neg_one_eq_beta {s : ℕ} (hs : 0 < s) :
    phi s (-1) = (2 : ℝ) ^ (s + 1) * beta (s + 1) := by
  rw [← phiAtNegOne_eq, ← (hasSum_phi_of_abs_le_one s hs (z := -1) (by norm_num)).tsum_eq]
  rfl

private noncomputable def kernel (z t : ℝ) : ℝ := (1 - z * Real.exp (-t))⁻¹

private noncomputable def kernelRatio (z t : ℝ) : ℝ := Real.exp (-t) * kernel z t

private theorem kernel_pos {z t : ℝ} (hz : z ≤ 0) : 0 < kernel z t := by
  unfold kernel
  apply inv_pos.mpr
  linarith [mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_nonneg (-t))]

private theorem kernel_le_one {z t : ℝ} (hz : z ≤ 0) : kernel z t ≤ 1 := by
  unfold kernel
  have hp : z * Real.exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_nonneg _)
  exact (inv_le_one₀ (by linarith)).mpr (by linarith)

private theorem kernelRatio_mem_Icc {z t : ℝ} (hz : z ≤ 0) (ht : 0 ≤ t) :
    kernelRatio z t ∈ Icc (0 : ℝ) 1 := by
  have h := (Real.exp_le_one_iff).mpr (neg_nonpos.mpr ht)
  exact ⟨mul_nonneg (Real.exp_nonneg _) (kernel_pos hz).le,
    (mul_le_mul h (kernel_le_one hz) (kernel_pos hz).le zero_le_one).trans_eq (one_mul 1)⟩

private noncomputable def localIntegrand (s : ℕ) (z : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  laplaceWeight s (1 / 2) t * kernel z t * kernelRatio z t ^ k

/-- Taylor coefficient of `phi` at a nonpositive real point. -/
@[no_expose] noncomputable def phiLocalCoeff (s : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  ∫ t, localIntegrand s z k t ∂positiveMeasure

private theorem norm_localIntegrand_le (s k : ℕ) {z t : ℝ} (hz : z ≤ 0) (ht : 0 ≤ t) :
    ‖localIntegrand s z k t‖ ≤ laplaceWeight s (1 / 2) t := by
  have ht' := laplaceWeight_nonneg s (1 / 2) ht
  obtain ⟨h₀, h₁⟩ := kernelRatio_mem_Icc hz ht
  have hk := pow_le_one₀ h₀ h₁ (n := k)
  unfold localIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht' (kernel_pos hz).le) (pow_nonneg h₀ _))]
  calc
    _ ≤ (laplaceWeight s (1 / 2) t * kernel z t) * 1 :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg ht' (kernel_pos hz).le)
    _ ≤ _ := by rw [mul_one]; exact (mul_le_mul_of_nonneg_left (kernel_le_one hz) ht').trans_eq (mul_one _)

private theorem ae_norm_localIntegrand_le (s k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    ∀ᵐ t ∂positiveMeasure, ‖localIntegrand s z k t‖ ≤ laplaceWeight s (1 / 2) t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_localIntegrand_le s k hz (le_of_lt ht)

private theorem integrable_localIntegrand (s k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    Integrable (localIntegrand s z k) positiveMeasure := by
  apply (laplaceWeight_integrable s (by norm_num : (0 : ℝ) < 1 / 2)).mono' _ (ae_norm_localIntegrand_le s k hz)
  unfold localIntegrand laplaceWeight kernelRatio kernel
  fun_prop

theorem hasFPowerSeriesOnBall_phi (s : ℕ) {z : ℝ} (hz : z ≤ 0) :
    HasFPowerSeriesOnBall (phi s) (FormalMultilinearSeries.ofScalars ℝ (phiLocalCoeff s z)) z 1 := by
  have hI (k : ℕ) := integrable_localIntegrand s k hz
  have hW := laplaceWeight_integrable s (by norm_num : (0 : ℝ) < 1 / 2)
  let B := ∫ t, laplaceWeight s (1 / 2) t ∂positiveMeasure
  have hB : 0 ≤ B := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ laplaceWeight_nonneg _ _ (le_of_lt ht)
  have hdom (k : ℕ) : (∫ t, ‖localIntegrand s z k t‖ ∂positiveMeasure) ≤ B :=
    integral_mono_ae (hI k).norm hW (ae_norm_localIntegrand_le s k hz)
  constructor
  · apply FormalMultilinearSeries.le_radius_of_bound _ B (r := 1)
    intro k
    simp only [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
    exact (norm_integral_le_integral_norm _).trans (hdom k)
  · exact one_pos
  · intro y hy
    have hy' : |y| < 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs] using hy
    let F (k : ℕ) (t : ℝ) := y ^ k * localIntegrand s z k t
    have hf (k : ℕ) : Integrable (F k) positiveMeasure := (hI k).const_mul _
    have hnorm (k : ℕ) : ∫ t, ‖F k t‖ ∂positiveMeasure =
        |y| ^ k * ∫ t, ‖localIntegrand s z k t‖ ∂positiveMeasure := by
      simp only [F, norm_mul, norm_pow, Real.norm_eq_abs y, integral_const_mul]
    have hfsum : Summable (fun k ↦ ∫ t, ‖F k t‖ ∂positiveMeasure) := by
      apply ((summable_geometric_of_lt_one (abs_nonneg _) hy').mul_right B).of_norm_bounded
      intro k
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm]
      exact mul_le_mul_of_nonneg_left (hdom k) (pow_nonneg (abs_nonneg _) _)
    have h := hasSum_integral_of_summable_integral_norm hf hfsum
    have he : (∫ t, (∑' k, F k t) ∂positiveMeasure) = phi s (z + y) := by
      unfold phi
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      obtain ⟨h₀, h₁⟩ := kernelRatio_mem_Icc hz (le_of_lt ht)
      have hyq : ‖y * kernelRatio z t‖ < 1 := by
        rw [norm_mul, Real.norm_eq_abs y, Real.norm_of_nonneg h₀]
        exact ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (mul_one _)).trans_lt hy'
      have hs := ((hasSum_geometric_of_norm_lt_one hyq).mul_left
        (laplaceWeight s (1 / 2) t * kernel z t)).tsum_eq
      have hF : (fun k ↦ F k t) =
          fun k ↦ (laplaceWeight s (1 / 2) t * kernel z t) * (y * kernelRatio z t) ^ k := by
        funext k
        simp only [F, localIntegrand, mul_pow]
        ring
      change (∑' k, F k t) = _
      rw [hF, hs]
      unfold kernelRatio kernel
      have hden : 1 - z * Real.exp (-t) ≠ 0 := by
        have := kernel_pos (t := t) hz
        exact fun he ↦ (by simp [kernel, he] at this : False)
      have hden' : 1 - (z + y) * Real.exp (-t) ≠ 0 := by
        have hyt : y * Real.exp (-t) < 1 := by
          have hy₁ : y < 1 := (le_abs_self y).trans_lt hy'
          have ht₁ := Real.exp_le_one_iff.mpr (by linarith [show 0 < t from ht] : -t ≤ 0)
          exact (mul_lt_mul_of_pos_right hy₁ (Real.exp_pos _)).trans_le (by simpa using ht₁)
        linarith [mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_nonneg (-t))]
      field_simp
      ring
    have hterm (k : ℕ) : (∫ t, F k t ∂positiveMeasure) = phiLocalCoeff s z k * y ^ k := by
      rw [show F k = (fun t ↦ y ^ k * localIntegrand s z k t) from rfl,
        integral_const_mul]
      rw [phiLocalCoeff, mul_comm]
    simpa only [hterm, he, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h

theorem phiLocalCoeff_zero (s k : ℕ) :
    phiLocalCoeff s 0 k = 1 / ((k : ℝ) + 1 / 2) ^ (s + 1) := by
  unfold phiLocalCoeff
  have he : localIntegrand s 0 k = laplaceWeight s ((k : ℝ) + 1 / 2) := by
    funext t
    simpa [localIntegrand, kernelRatio, kernel] using laplace_summand_eq s k 1 t
  rw [he, integral_laplaceWeight s (by positivity)]

theorem hasFPowerSeriesOnBall_phi_zero (s : ℕ) :
    HasFPowerSeriesOnBall (phi s) (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 / 2) ^ (s + 1))) 0 1 := by
  rw [← show phiLocalCoeff s 0 = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 / 2) ^ (s + 1)) from
    funext (phiLocalCoeff_zero s)]
  exact hasFPowerSeriesOnBall_phi s le_rfl

/-- The half-integer generating functions, with the order-zero geometric
series included as the first coordinate of the system. -/
noncomputable def halfPhi (j : ℕ) (z : ℝ) : ℝ :=
  match j with
  | 0 => (1 - z)⁻¹
  | s + 1 => phi s z

theorem hasSum_halfPhi (j : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n : ℝ) + 1 / 2) ^ j) (halfPhi j z) := by
  cases j with
  | zero => simpa [halfPhi, Real.norm_eq_abs] using
      hasSum_geometric_of_norm_lt_one (ξ := z) (by simpa only [Real.norm_eq_abs] using hz)
  | succ j =>
    have hz' : z ∈ Metric.eball (0 : ℝ) 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs] using hz
    have h := (hasFPowerSeriesOnBall_phi_zero j).hasSum hz'
    simpa only [halfPhi, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      div_eq_mul_inv, one_mul, mul_comm] using h

private theorem hasSum_mul_deriv_phi (s : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1)) (z * deriv (phi s) z) := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 / 2) ^ (s + 1))
  have hz' : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs] using hz
  have hp : HasFPowerSeriesOnBall (phi s) p 0 1 := hasFPowerSeriesOnBall_phi_zero s
  have he (n : ℕ) : p.derivSeries n (fun _ ↦ z) z =
      ((n + 1 : ℕ) : ℝ) * z ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (s + 1) := by
    rw [FormalMultilinearSeries.derivSeries_apply_diag]
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, nsmul_eq_mul]
    ring
  have h' : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * z ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (s + 1)) (z * deriv (phi s) z) := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ) z).hasSum (hp.fderiv.hasSum hz')
    simpa only [ContinuousLinearMap.apply_apply, he, zero_add, fderiv_eq_smul_deriv,
      smul_eq_mul] using h
  have h₀ : (∑ n ∈ Finset.range 1, (n : ℝ) * z ^ n /
      ((n : ℝ) + 1 / 2) ^ (s + 1)) = 0 := by
    rw [Finset.sum_range_one]
    simp
  let f (n : ℕ) : ℝ := (n : ℝ) * z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1)
  have hf := (hasSum_nat_add_iff (f := f) (g := z * deriv (phi s) z) 1).mp h'
  change HasSum f (z * deriv (phi s) z + ∑ n ∈ Finset.range 1, f n) at hf
  rw [show (∑ n ∈ Finset.range 1, f n) = 0 from h₀, add_zero] at hf
  exact hf

private theorem halfPhi_ode_of_abs_lt_one (s : ℕ) {z : ℝ} (hz : |z| < 1) :
    z * deriv (phi s) z + phi s z / 2 = halfPhi s z := by
  have h := (hasSum_mul_deriv_phi s hz).add
    ((hasSum_halfPhi (s + 1) hz).mul_left (1 / 2 : ℝ))
  have he (n : ℕ) : (n : ℝ) * z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1) +
      1 / 2 * (z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1)) =
      z ^ n / ((n : ℝ) + 1 / 2) ^ s := by
    rw [pow_succ]
    field_simp
  change HasSum (fun n : ℕ ↦ (n : ℝ) * z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1) +
    1 / 2 * (z ^ n / ((n : ℝ) + 1 / 2) ^ (s + 1)))
    (z * deriv (phi s) z + 1 / 2 * phi s z) at h
  simp_rw [he] at h
  have hh := h.unique (hasSum_halfPhi s hz)
  simpa [div_eq_mul_inv, mul_comm] using hh

theorem analyticAt_halfPhi (s : ℕ) {z : ℝ} (hz : z ≤ 0) : AnalyticAt ℝ (halfPhi s) z := by
  cases s with
  | zero =>
    have h : AnalyticAt ℝ (fun z : ℝ ↦ 1 - z) z := analyticAt_const.sub analyticAt_id
    exact h.inv (by linarith)
  | succ s => exact (hasFPowerSeriesOnBall_phi s hz).analyticAt

/-- Differential equation for the half-integer generating functions on
the negative real axis, including the evaluation point of the paper. -/
theorem halfPhi_ode (s : ℕ) {z : ℝ} (hz : z < 0) :
    z * deriv (phi s) z + phi s z / 2 = halfPhi s z := by
  have hΦ : AnalyticOnNhd ℝ (phi s) (Iio (0 : ℝ)) :=
    fun _ hx ↦ (hasFPowerSeriesOnBall_phi s hx.le).analyticAt
  have hL : AnalyticOnNhd ℝ (fun z ↦ z * deriv (phi s) z + phi s z / 2) (Iio (0 : ℝ)) := by
    intro x hx
    exact (analyticAt_id.mul (hΦ.deriv x hx)).add ((hΦ x hx).div analyticAt_const (by norm_num))
  have hR : AnalyticOnNhd ℝ (halfPhi s) (Iio (0 : ℝ)) := fun _ hx ↦ analyticAt_halfPhi s hx.le
  have he : (fun z ↦ z * deriv (phi s) z + phi s z / 2) =ᶠ[nhds (-1 / 2 : ℝ)] halfPhi s := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)
      (by norm_num : (-1 / 2 : ℝ) < 0)] with x hx
    exact halfPhi_ode_of_abs_lt_one s (abs_lt.mpr (by exact ⟨hx.1, hx.2.trans zero_lt_one⟩))
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_Iio _).isPreconnected
    (by norm_num : (-1 / 2 : ℝ) ∈ Iio 0) he hz

end EvenBeta
