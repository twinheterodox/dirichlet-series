module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/ContourLine.lean (Apache-2.0).
Second integration by parts for the fourth derivative. See NOTICE for credits and licenses. -/
public import Beta38.Analytic.ContourLine
public import Beta38.Analytic.Fourth

@[expose] public section

noncomputable section
namespace Beta38.Analytic.CO
open Complex Real MeasureTheory Set Filter Topology Metric

variable {f : ℂ → ℂ} {a ρ : ℝ}

theorem line_ibp_four (hf : DifferentiableOn ℂ f {z | a < z.re}) (ha : a < ρ) (h0 : Decays f ρ)
    (N : ℕ) (hN : ρ ≤ N) :
    ∫ y : ℝ, deriv (deriv f) (vline ((N : ℝ) + 1 / 2) y) * ker2 (vline ((N : ℝ) + 1 / 2) y) =
      ∫ y : ℝ, f (vline ((N : ℝ) + 1 / 2) y) * ker4 (vline ((N : ℝ) + 1 / 2) y) := by
  set c : ℝ := (N : ℝ) + 1 / 2 with hc
  set φ := vline c with hφdef
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf1 : DifferentiableOn ℂ (deriv f) {z | a < z.re} := hf.deriv hopen
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) {z | a < z.re} := hf1.deriv hopen
  have h1 := h0.deriv hf ha
  have h2 := h1.deriv hf1 (by linarith)
  obtain ⟨C0, hC0, hb0⟩ := h0
  obtain ⟨C1, hC1, hb1⟩ := h1
  obtain ⟨C2, hC2, hb2⟩ := h2
  have hin : ∀ y, φ y ∈ {z : ℂ | a < z.re} := by
    intro y; show a < (φ y).re; simp only [hφdef, vline_re]; linarith
  have hnhds : ∀ y, {z : ℂ | a < z.re} ∈ 𝓝 (φ y) := fun y => hopen.mem_nhds (hin y)
  have hsin : ∀ y, 1 ≤ ‖Complex.sin (π * φ y)‖ := fun y =>
    one_le_norm_sin_of_re N (by simp [hφdef, hc])
  have hsin0 : ∀ y, Complex.sin (π * φ y) ≠ 0 := fun y => sin_pi_ne_zero_of_one_le (hsin y)
  -- pointwise bounds on the line
  have hB0 : ∀ y, ‖f (φ y)‖ ≤ C0 * (1 + y ^ 2)⁻¹ := by
    intro y
    have := hb0 (φ y) (by simp [hφdef]; linarith)
    simpa [hφdef] using this.trans (div_one_add_norm_sq_le (φ y) hC0)
  have hB1 : ∀ y, ‖deriv f (φ y)‖ ≤ C1 * (1 + y ^ 2)⁻¹ := by
    intro y
    have := hb1 (φ y) (by simp [hφdef]; linarith)
    simpa [hφdef] using this.trans (div_one_add_norm_sq_le (φ y) hC1)
  have hB2 : ∀ y, ‖deriv (deriv f) (φ y)‖ ≤ C2 * (1 + y ^ 2)⁻¹ := by
    intro y
    have := hb2 (φ y) (by simp [hφdef]; linarith)
    simpa [hφdef] using this.trans (div_one_add_norm_sq_le (φ y) hC2)
  -- the two integrands
  set G1 : ℝ → ℂ := fun y => deriv (deriv f) (φ y) * ker2 (φ y) with hG1
  set G2 : ℝ → ℂ := fun y => f (φ y) * ker4 (φ y) with hG2
  have hφc : Continuous φ := continuous_vline c
  have hG1c : Continuous G1 := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (g := deriv (deriv f))
        ((hf2.differentiableAt (hnhds y)).continuousAt) hφc.continuousAt
    · exact ContinuousAt.comp (g := ker2)
        ((hasDerivAt_ker2 (hsin0 y)).differentiableAt.continuousAt) hφc.continuousAt
  have hG2c : Continuous G2 := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (g := f)
        ((hf.differentiableAt (hnhds y)).continuousAt) hφc.continuousAt
    · exact ContinuousAt.comp (g := ker4)
        ((differentiableAt_ker4 (hsin0 y)).continuousAt) hφc.continuousAt
  have hpi : 0 ≤ π := Real.pi_pos.le
  have hG1i : Integrable G1 := by
    refine BetaIrr.Analytic.integrable_of_bound_inv_one_add_sq (C := C2 * (3 * π ^ 3)) hG1c (fun y => ?_)
    simp only [hG1, norm_mul]
    have := norm_ker2_le_of_one_le (hsin y)
    calc ‖deriv (deriv f) (φ y)‖ * ‖ker2 (φ y)‖ ≤ (C2 * (1 + y ^ 2)⁻¹) * (3 * π ^ 3) :=
          mul_le_mul (hB2 y) this (norm_nonneg _) (by positivity)
      _ = C2 * (3 * π ^ 3) * (1 + y ^ 2)⁻¹ := by ring
  have hG2i : Integrable G2 := by
    refine BetaIrr.Analytic.integrable_of_bound_inv_one_add_sq (C := C0 * (1000000000)) hG2c
      (fun y => ?_)
    simp only [hG2, norm_mul]
    have := norm_ker4_le_of_one_le (hsin y)
    calc ‖f (φ y)‖ * ‖ker4 (φ y)‖ ≤ (C0 * (1 + y ^ 2)⁻¹) * (1000000000) :=
          mul_le_mul (hB0 y) this (norm_nonneg _) (by positivity)
      _ = C0 * (1000000000) * (1 + y ^ 2)⁻¹ := by ring
  -- the primitive Φ = f'k − fk'
  set Φ : ℝ → ℂ := fun y => deriv f (φ y) * ker2 (φ y) - f (φ y) * ker3 (φ y) with hΦdef
  have hΦ : ∀ y, HasDerivAt Φ (I * (G1 y - G2 y)) y := by
    intro y
    have hφ := hasDerivAt_vline c y
    have hA : HasDerivAt (fun y => deriv f (φ y)) (deriv (deriv f) (φ y) * I) y :=
      (hf1.differentiableAt (hnhds y)).hasDerivAt.comp y hφ
    have hB : HasDerivAt (fun y => ker2 (φ y)) (ker3 (φ y) * I) y :=
      (hasDerivAt_ker2 (hsin0 y)).comp y hφ
    have hC : HasDerivAt (fun y => f (φ y)) (deriv f (φ y) * I) y :=
      (hf.differentiableAt (hnhds y)).hasDerivAt.comp y hφ
    have hD : HasDerivAt (fun y => ker3 (φ y)) (ker4 (φ y) * I) y :=
      (hasDerivAt_ker3 (hsin0 y)).comp y hφ
    convert (hA.mul hB).sub (hC.mul hD) using 1
    simp only [hG1, hG2]
    ring
  have hΦ'i : Integrable (fun y => I * (G1 y - G2 y)) := (hG1i.sub hG2i).const_mul I
  have hΦb : ∀ y, ‖Φ y‖ ≤ (C1 * (3 * π ^ 3) + C0 * (14 * π ^ 4)) * (1 + y ^ 2)⁻¹ := by
    intro y
    simp only [hΦdef]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul (hB1 y) (norm_ker2_le_of_one_le (hsin y)) (norm_nonneg _)
      (by positivity)
    have e2 := mul_le_mul (hB0 y) (norm_ker3_le_of_one_le (hsin y)) (norm_nonneg _)
      (by positivity)
    nlinarith
  have hbot : Tendsto Φ atBot (𝓝 0) :=
    squeeze_zero_norm hΦb (by simpa using tendsto_inv_one_add_sq_atBot.const_mul _)
  have htop : Tendsto Φ atTop (𝓝 0) :=
    squeeze_zero_norm hΦb (by simpa using tendsto_inv_one_add_sq_atTop.const_mul _)
  have hint := integral_of_hasDerivAt_of_tendsto hΦ hΦ'i hbot htop
  rw [sub_zero, integral_const_mul, integral_sub hG1i hG2i] at hint
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have := (mul_eq_zero.1 hint).resolve_left hI
  exact sub_eq_zero.1 this


theorem hasSum_alt_fourth_deriv (hf : DifferentiableOn ℂ f {z | a < z.re}) (ha : a < ρ)
    (h0 : Decays f ρ) (N : ℕ) (hN : ρ + 1 / 2 ≤ N) :
    HasSum (fun r : ℕ => (-1 : ℂ) ^ (r + N + 1) *
      (deriv (deriv (deriv (deriv f))) ((r + N + 1 : ℕ) : ℂ) / 24))
      (-(1 / (48 * π)) * ∫ y : ℝ, f (vline ((N : ℝ) + 1 / 2) y) *
        ker4 (vline ((N : ℝ) + 1 / 2) y)) := by
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf1 := hf.deriv hopen
  have hd := (h0.deriv hf ha).deriv hf1 (by linarith)
  have h := (hasSum_alt_second_deriv (hf1.deriv hopen) (by linarith) hd N (by linarith)).div_const 12
  rw [line_ibp_four hf ha h0 N (by linarith)] at h
  convert h using 1
  · funext r
    ring
  · ring

end Beta38.Analytic.CO
