module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/ContourLine.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.ContourKernel

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Real MeasureTheory Set Filter Topology Metric
open BetaIrr.Analytic (cscPi Fker)

def Decays (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ρ ≤ z.re → ‖f z‖ ≤ C / (1 + ‖z‖) ^ 2

lemma Decays.deriv {f : ℂ → ℂ} {a ρ : ℝ} (hf : DifferentiableOn ℂ f {z | a < z.re}) (ha : a < ρ)
    (h : Decays f ρ) : Decays (deriv f) (ρ + 1 / 4) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨16 * C, by positivity, fun z hz => ?_⟩
  have hR : (0 : ℝ) < 1 / 4 := by norm_num
  have hcl : ∀ w ∈ closedBall z (1 / 4), ρ ≤ w.re := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at h1
    have := (abs_le.1 (h1.trans hw)).1
    linarith
  have hd : DiffContOnCl ℂ f (ball z (1 / 4)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hR.ne']
    exact hf.mono (fun w hw => lt_of_lt_of_le ha (hcl w hw))
  have hsph : ∀ w ∈ sphere z (1 / 4), ‖f w‖ ≤ 4 * C / (1 + ‖z‖) ^ 2 := by
    intro w hw
    have hw' := hb w (hcl w (sphere_subset_closedBall hw))
    rw [mem_sphere, dist_eq_norm] at hw
    have h1 : ‖z‖ ≤ ‖w‖ + 1 / 4 := by
      have := norm_sub_norm_le z w
      rw [norm_sub_rev] at this; linarith
    have h2 : (1 + ‖z‖) ^ 2 ≤ 4 * (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
    calc ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2 := hw'
      _ ≤ 4 * C / (1 + ‖z‖) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 hC]
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hsph
  calc ‖_root_.deriv f z‖ ≤ 4 * C / (1 + ‖z‖) ^ 2 / (1 / 4) := this
    _ = 16 * C / (1 + ‖z‖) ^ 2 := by ring

lemma Decays.mono {f : ℂ → ℂ} {ρ ρ' : ℝ} (h : Decays f ρ) (hρ : ρ ≤ ρ') : Decays f ρ' := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun z hz => hb z (hρ.trans hz)⟩

lemma div_one_add_norm_sq_le (w : ℂ) {C : ℝ} (hC : 0 ≤ C) :
    C / (1 + ‖w‖) ^ 2 ≤ C * (1 + w.im ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left hC (by positivity) ?_
  have h := Complex.abs_im_le_norm w
  have h2 : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [norm_nonneg w]

lemma tendsto_inv_one_add_sq_atTop :
    Tendsto (fun y : ℝ => (1 + y ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))

lemma tendsto_inv_one_add_sq_atBot :
    Tendsto (fun y : ℝ => (1 + y ^ 2)⁻¹) atBot (𝓝 0) := by
  have := tendsto_inv_one_add_sq_atTop.comp tendsto_neg_atBot_atTop
  refine this.congr (fun y => ?_)
  simp

section Line

variable {f : ℂ → ℂ} {a ρ : ℝ}

def vline (c : ℝ) (y : ℝ) : ℂ := (c : ℂ) + (y : ℂ) * I

@[simp] lemma vline_re (c y : ℝ) : (vline c y).re = c := by simp [vline]
@[simp] lemma vline_im (c y : ℝ) : (vline c y).im = y := by simp [vline]

lemma hasDerivAt_vline (c y : ℝ) : HasDerivAt (vline c) I y := by
  unfold vline
  simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)

lemma continuous_vline (c : ℝ) : Continuous (vline c) := by unfold vline; fun_prop

theorem line_ibp (hf : DifferentiableOn ℂ f {z | a < z.re}) (ha : a < ρ) (h0 : Decays f ρ)
    (N : ℕ) (hN : ρ ≤ N) :
    ∫ y : ℝ, deriv (deriv f) (vline ((N : ℝ) + 1 / 2) y) * cscPi (vline ((N : ℝ) + 1 / 2) y) =
      ∫ y : ℝ, f (vline ((N : ℝ) + 1 / 2) y) * ker2 (vline ((N : ℝ) + 1 / 2) y) := by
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
  set G1 : ℝ → ℂ := fun y => deriv (deriv f) (φ y) * cscPi (φ y) with hG1
  set G2 : ℝ → ℂ := fun y => f (φ y) * ker2 (φ y) with hG2
  have hφc : Continuous φ := continuous_vline c
  have hG1c : Continuous G1 := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (g := deriv (deriv f))
        ((hf2.differentiableAt (hnhds y)).continuousAt) hφc.continuousAt
    · exact ContinuousAt.comp (g := cscPi)
        ((hasDerivAt_cscPi (hsin0 y)).differentiableAt.continuousAt) hφc.continuousAt
  have hG2c : Continuous G2 := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (g := f)
        ((hf.differentiableAt (hnhds y)).continuousAt) hφc.continuousAt
    · exact ContinuousAt.comp (g := ker2)
        ((differentiableAt_ker2 (hsin0 y)).continuousAt) hφc.continuousAt
  have hpi : 0 ≤ π := Real.pi_pos.le
  have hG1i : Integrable G1 := by
    refine BetaIrr.Analytic.integrable_of_bound_inv_one_add_sq (C := C2 * π) hG1c (fun y => ?_)
    simp only [hG1, norm_mul]
    have := norm_cscPi_le_of_one_le (hsin y)
    calc ‖deriv (deriv f) (φ y)‖ * ‖cscPi (φ y)‖ ≤ (C2 * (1 + y ^ 2)⁻¹) * π :=
          mul_le_mul (hB2 y) this (norm_nonneg _) (by positivity)
      _ = C2 * π * (1 + y ^ 2)⁻¹ := by ring
  have hG2i : Integrable G2 := by
    refine BetaIrr.Analytic.integrable_of_bound_inv_one_add_sq (C := C0 * (3 * π ^ 3)) hG2c
      (fun y => ?_)
    simp only [hG2, norm_mul]
    have := norm_ker2_le_of_one_le (hsin y)
    calc ‖f (φ y)‖ * ‖ker2 (φ y)‖ ≤ (C0 * (1 + y ^ 2)⁻¹) * (3 * π ^ 3) :=
          mul_le_mul (hB0 y) this (norm_nonneg _) (by positivity)
      _ = C0 * (3 * π ^ 3) * (1 + y ^ 2)⁻¹ := by ring
  -- the primitive Φ = f'k − fk'
  set Φ : ℝ → ℂ := fun y => deriv f (φ y) * cscPi (φ y) - f (φ y) * kd (φ y) with hΦdef
  have hΦ : ∀ y, HasDerivAt Φ (I * (G1 y - G2 y)) y := by
    intro y
    have hφ := hasDerivAt_vline c y
    have hA : HasDerivAt (fun y => deriv f (φ y)) (deriv (deriv f) (φ y) * I) y :=
      (hf1.differentiableAt (hnhds y)).hasDerivAt.comp y hφ
    have hB : HasDerivAt (fun y => cscPi (φ y)) (kd (φ y) * I) y :=
      (hasDerivAt_cscPi (hsin0 y)).comp y hφ
    have hC : HasDerivAt (fun y => f (φ y)) (deriv f (φ y) * I) y :=
      (hf.differentiableAt (hnhds y)).hasDerivAt.comp y hφ
    have hD : HasDerivAt (fun y => kd (φ y)) (ker2 (φ y) * I) y :=
      (hasDerivAt_kd (hsin0 y)).comp y hφ
    convert (hA.mul hB).sub (hC.mul hD) using 1
    simp only [hG1, hG2]
    ring
  have hΦ'i : Integrable (fun y => I * (G1 y - G2 y)) := (hG1i.sub hG2i).const_mul I
  have hΦb : ∀ y, ‖Φ y‖ ≤ (C1 * π + C0 * (2 * π ^ 2)) * (1 + y ^ 2)⁻¹ := by
    intro y
    simp only [hΦdef]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul (hB1 y) (norm_cscPi_le_of_one_le (hsin y)) (norm_nonneg _)
      (by positivity)
    have e2 := mul_le_mul (hB0 y) (norm_kd_le_of_one_le (hsin y)) (norm_nonneg _)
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

theorem hasSum_alt_second_deriv (hf : DifferentiableOn ℂ f {z | a < z.re}) (ha : a < ρ)
    (h0 : Decays f ρ) (N : ℕ) (hN : ρ ≤ N) :
    HasSum (fun r : ℕ => (-1 : ℂ) ^ (r + N + 1) * (deriv (deriv f) ((r + N + 1 : ℕ) : ℂ) / 2))
      (-(1 / (4 * π)) * ∫ y : ℝ, f (vline ((N : ℝ) + 1 / 2) y) *
        ker2 (vline ((N : ℝ) + 1 / 2) y)) := by
  set m : ℕ := N + 1 with hm
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf1 : DifferentiableOn ℂ (deriv f) {z | a < z.re} := hf.deriv hopen
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) {z | a < z.re} := hf1.deriv hopen
  have h2 := (h0.deriv hf ha).deriv hf1 (by linarith)
  obtain ⟨C2, hC2, hb2⟩ := h2
  set g : ℂ → ℂ := fun z => (-1 : ℂ) ^ m * (deriv (deriv f) (z + m) / 2) with hgdef
  have hg : DifferentiableOn ℂ g {z | (-3 / 4 : ℝ) < z.re} := by
    intro z hz
    have hz' : a < (z + m).re := by
      simp only [mem_ofPred_eq] at hz
      simp only [Complex.add_re, Complex.natCast_re, hm]
      push_cast
      linarith
    have hd : DifferentiableAt ℂ (fun z : ℂ => deriv (deriv f) (z + m)) z :=
      (hf2.differentiableAt (hopen.mem_nhds hz')).comp z
        ((differentiableAt_id).add (differentiableAt_const _))
    exact ((hd.div_const 2).const_mul _).differentiableWithinAt
  have hgb : ∀ z : ℂ, (-1 / 2 : ℝ) ≤ z.re →
      ‖g z‖ ≤ (C2 * (1 + m) ^ 2 / 2) * (1 + ‖z‖ ^ 2)⁻¹ := by
    intro z hz
    have hre : ρ + 1 / 4 + 1 / 4 ≤ (z + m).re := by
      simp only [Complex.add_re, Complex.natCast_re, hm]; push_cast; linarith
    have hbz := hb2 (z + m) hre
    have hnorm : ‖g z‖ = ‖deriv (deriv f) (z + m)‖ / 2 := by
      simp [hgdef]
    rw [hnorm]
    have hzm : ‖z‖ ≤ ‖z + m‖ + m := by
      have := norm_sub_le (z + m) (m : ℂ)
      simpa using this
    have hA : 1 + ‖z‖ ^ 2 ≤ (1 + m) ^ 2 * (1 + ‖z + m‖) ^ 2 := by
      have h1 : 1 + ‖z‖ ≤ (1 + m) * (1 + ‖z + m‖) := by
        nlinarith [norm_nonneg (z + m), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h2 : (1 + ‖z‖) ^ 2 ≤ ((1 + m) * (1 + ‖z + m‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [norm_nonneg z]
    have hpos : 0 < (1 + ‖z + m‖) ^ 2 := by positivity
    have hpos2 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    calc ‖deriv (deriv f) (z + m)‖ / 2 ≤ C2 / (1 + ‖z + m‖) ^ 2 / 2 := by gcongr
      _ ≤ (C2 * (1 + m) ^ 2 / 2) * (1 + ‖z‖ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hA hC2]
  have hcZ : ∀ k : ℤ, (-1 / 2 : ℝ) ≠ k := by
    intro k hk
    have h2k : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
    have : (2 * k : ℤ) = -1 := by exact_mod_cast h2k
    omega
  have hz : ∀ t : ℕ, (t : ℝ) < (-1 / 2 : ℝ) → g t = 0 := by
    intro t ht
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h := BetaIrr.Analytic.hasSum_alternating_eq_line_integral hg hgb (by norm_num) (by norm_num)
    hcZ hz
  have hpt : ∀ y : ℝ, Fker g (((-1 / 2 : ℝ) : ℂ) + y * I) =
      deriv (deriv f) (vline ((N : ℝ) + 1 / 2) y) * cscPi (vline ((N : ℝ) + 1 / 2) y) / 2 := by
    intro y
    unfold Fker
    simp only [hgdef]
    have e1 : ((-1 / 2 : ℝ) : ℂ) + y * I + (m : ℂ) = vline ((N : ℝ) + 1 / 2) y := by
      simp only [vline, hm]; push_cast; ring
    have e2 : ((-1 / 2 : ℝ) : ℂ) + y * I = vline ((N : ℝ) + 1 / 2) y - (m : ℂ) := by
      rw [← e1]; ring
    rw [e1, e2, cscPi_sub_nat]
    have hm1 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    linear_combination
      (deriv (deriv f) (vline ((N : ℝ) + 1 / 2) y) * cscPi (vline ((N : ℝ) + 1 / 2) y) / 2) * hm1
  have hval : (-(1 / (2 * π)) * ∫ y : ℝ, Fker g (((-1 / 2 : ℝ) : ℂ) + y * I)) =
      -(1 / (4 * π)) * ∫ y : ℝ, f (vline ((N : ℝ) + 1 / 2) y) *
        ker2 (vline ((N : ℝ) + 1 / 2) y) := by
    simp_rw [hpt]
    rw [integral_div, line_ibp hf ha h0 N hN]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hval] at h
  convert h using 1
  funext t
  simp only [hgdef]
  have e : ((t : ℕ) : ℂ) + (m : ℂ) = ((t + N + 1 : ℕ) : ℂ) := by simp only [hm]; push_cast; ring
  rw [e, show t + N + 1 = t + m by omega, pow_add]
  ring

end Line

end Beta38.Analytic.CO
