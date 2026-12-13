module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/ContourRay.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.LineFourth

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Real MeasureTheory Set Filter Topology Metric
open BetaIrr.Analytic (cscPi Fker)

theorem ray_rotation {h : ℂ → ℂ} {c M η K δ : ℝ} (hM : 0 < M) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hh : DifferentiableOn ℂ h ({z : ℂ | 0 < z.im} ∪ ball (c : ℂ) δ))
    (hdec : ∀ w : ℂ, 1 ≤ w.im → c ≤ w.re → ‖h w‖ ≤ K / (1 + w.im) ^ 2)
    (hint1 : IntegrableOn (fun y : ℝ => h (vline c y)) (Ioi 0))
    (hint2 : IntegrableOn (fun y : ℝ => h (c + y * ((M : ℂ) * (η + I))) * ((M : ℂ) * (η + I)))
      (Ioi 0)) :
    I * ∫ y in Ioi (0 : ℝ), h (vline c y) =
      ∫ y in Ioi (0 : ℝ), h (c + y * ((M : ℂ) * (η + I))) * ((M : ℂ) * (η + I)) := by
  set v : ℂ := (M : ℂ) * (η + I) with hv
  obtain ⟨P, hP⟩ := BetaIrr.Analytic.exists_prim_upper_union_ball c δ hδ hh
  set U := {z : ℂ | 0 < z.im} ∪ ball (c : ℂ) δ with hUdef
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).union isOpen_ball
  have hcU : (c : ℂ) ∈ U := Or.inr (mem_ball_self hδ)
  -- vertical segment
  have hA : ∀ Y : ℝ, 0 ≤ Y → (∫ y in (0 : ℝ)..Y, h (vline c y)) * I = P (c + Y * I) - P c := by
    intro Y hY
    rw [← intervalIntegral.integral_mul_const]
    refine BetaIrr.Analytic.integral_line_eq_sub hU hh hP (c : ℂ) I hY (fun y hy => ?_)
    rcases hy.1.eq_or_lt with h0 | h0
    · subst h0; simpa using hcU
    · exact Or.inl (by simpa using h0)
  -- ray segment
  have hB : ∀ T : ℝ, 0 ≤ T → ∫ y in (0 : ℝ)..T, h (c + y * v) * v = P (c + T * v) - P c := by
    intro T hT
    refine BetaIrr.Analytic.integral_line_eq_sub hU hh hP (c : ℂ) v hT (fun y hy => ?_)
    rcases hy.1.eq_or_lt with h0 | h0
    · subst h0; simpa using hcU
    · refine Or.inl ?_
      show 0 < ((c : ℂ) + y * v).im
      simp [hv]; positivity
  -- horizontal segment
  have hH : ∀ Y : ℝ, 0 < Y →
      ∫ t in (0 : ℝ)..1, h ((c + Y * I) + t * ((η * Y : ℝ) : ℂ)) * ((η * Y : ℝ) : ℂ) =
        P ((c + Y * I) + (1 : ℝ) * ((η * Y : ℝ) : ℂ)) - P (c + Y * I) := by
    intro Y hY
    refine BetaIrr.Analytic.integral_line_eq_sub hU hh hP _ _ zero_le_one (fun t _ => ?_)
    refine Or.inl ?_
    show 0 < (((c : ℂ) + Y * I) + t * ((η * Y : ℝ) : ℂ)).im
    simpa using hY
  have hkey : ∀ Y : ℝ, (c : ℂ) + ((Y / M : ℝ) : ℂ) * v = (c + Y * I) + (1 : ℝ) * ((η * Y : ℝ) : ℂ) := by
    intro Y
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [hv]; push_cast; field_simp; ring
  set H : ℝ → ℂ := fun Y =>
    ∫ t in (0 : ℝ)..1, h ((c + Y * I) + t * ((η * Y : ℝ) : ℂ)) * ((η * Y : ℝ) : ℂ) with hHdef
  have hdiff : ∀ Y : ℝ, 0 < Y →
      (∫ y in (0 : ℝ)..(Y / M), h (c + y * v) * v) - (∫ y in (0 : ℝ)..Y, h (vline c y)) * I = H Y := by
    intro Y hY
    rw [hB (Y / M) (by positivity), hA Y hY.le, hkey, hHdef]
    dsimp only
    rw [hH Y hY]
    ring
  have hHb : ∀ Y : ℝ, 1 ≤ Y → ‖H Y‖ ≤ η * K / (1 + Y) := by
    intro Y hY
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := K / (1 + Y) ^ 2 * (η * Y))
      (f := fun t : ℝ => h ((c + Y * I) + t * ((η * Y : ℝ) : ℂ)) * ((η * Y : ℝ) : ℂ))
      (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := hdec ((c + Y * I) + t * ((η * Y : ℝ) : ℂ)) (by simpa using hY)
          (by simp; have := ht.1.le; positivity)
        simpa using this)
    simp only [sub_zero, abs_one, mul_one] at hb
    refine hb.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ η * K := mul_nonneg hη hK
    nlinarith [mul_nonneg h1 (show (0 : ℝ) ≤ Y * (1 + Y) by positivity)]
  have hHlim : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun Y : ℝ => η * K / (1 + Y)) ?_
      ((tendsto_const_nhds (x := η * K)).div_atTop
        (tendsto_atTop_add_const_left _ 1 tendsto_id))
    filter_upwards [eventually_ge_atTop 1] with Y hY
    exact hHb Y hY
  have L1 : Tendsto (fun Y : ℝ => ∫ y in (0 : ℝ)..(Y / M), h (c + y * v) * v) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), h (c + y * v) * v)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint2 (tendsto_id.atTop_div_const hM)
  have L2 : Tendsto (fun Y : ℝ => (∫ y in (0 : ℝ)..Y, h (vline c y)) * I) atTop
      (𝓝 ((∫ y in Ioi (0 : ℝ), h (vline c y)) * I)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint1 tendsto_id).mul_const I
  have L3 := L1.sub L2
  have L4 : Tendsto (fun Y : ℝ => (∫ y in (0 : ℝ)..(Y / M), h (c + y * v) * v) -
      (∫ y in (0 : ℝ)..Y, h (vline c y)) * I) atTop (𝓝 0) := by
    refine hHlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Y hY
    exact (hdiff Y hY).symm
  have := tendsto_nhds_unique L3 L4
  linear_combination -this

theorem integral_vline_eq_two_re {h : ℂ → ℂ} (c : ℝ) (hint : Integrable (fun y => h (vline c y)))
    (hconj : ∀ z, h ((starRingEnd ℂ) z) = (starRingEnd ℂ) (h z)) :
    ∫ y, h (vline c y) = ((2 * (∫ y in Ioi (0 : ℝ), h (vline c y)).re : ℝ) : ℂ) := by
  refine BetaIrr.Analytic.integral_eq_two_re_Ioi hint (fun y => ?_)
  have e : vline c (-y) = (starRingEnd ℂ) (vline c y) := by
    apply Complex.ext <;> simp [vline]
  simp only [e, hconj]

lemma sin_pi_ne_zero_near_half {z : ℂ} (N : ℕ) (hz : z ∈ ball (((N : ℝ) + 1 / 2 : ℝ) : ℂ) (1 / 4)) :
    Complex.sin (π * z) ≠ 0 := by
  refine BetaIrr.Analytic.sin_pi_ne_zero_of_re (fun k hk => ?_)
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := Complex.abs_re_le_norm (z - (((N : ℝ) + 1 / 2 : ℝ) : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 := abs_lt.1 (lt_of_le_of_lt h1 hz)
  rw [hk] at h2
  rcases le_or_gt k N with hkN | hkN
  · have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith [h2.1]
  · have : (N : ℝ) + 1 ≤ k := by exact_mod_cast hkN
    linarith [h2.2]

theorem hasSum_alt_ray {f : ℂ → ℂ} {a ρ M η : ℝ} (hf : DifferentiableOn ℂ f {z | a < z.re})
    (ha : a < ρ) (h0 : Decays f ρ) (N : ℕ) (hN : ρ + 1 / 2 ≤ N) (hM : 0 < M) (hη : 0 ≤ η)
    (hconj : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (hup : DifferentiableOn ℂ f {z | 0 < z.im})
    (hint : IntegrableOn (fun y : ℝ =>
      f ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * ((M : ℂ) * (η + I))) *
        ker4 ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * ((M : ℂ) * (η + I))) * ((M : ℂ) * (η + I)))
      (Ioi 0)) :
    HasSum (fun r : ℕ => (-1 : ℂ) ^ (r + N + 1) * (deriv (deriv (deriv (deriv f))) ((r + N + 1 : ℕ) : ℂ) / 24))
      ((((((1 / (24 * π) : ℝ) : ℂ) * I) * ∫ y in Ioi (0 : ℝ),
        f ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * ((M : ℂ) * (η + I))) *
          ker4 ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * ((M : ℂ) * (η + I))) *
            ((M : ℂ) * (η + I))).re : ℝ) : ℂ) := by
  set c : ℝ := (N : ℝ) + 1 / 2 with hc
  set v : ℂ := (M : ℂ) * (η + I) with hv
  set h : ℂ → ℂ := fun z => f z * ker4 z with hhdef
  have hS := hasSum_alt_fourth_deriv hf ha h0 N hN
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨C0, hC0, hb0⟩ := h0
  -- holomorphy of h on {Im > 0} ∪ B(c, 1/4)
  have hhol : DifferentiableOn ℂ h ({z : ℂ | 0 < z.im} ∪ ball (c : ℂ) (1 / 4)) := by
    intro z hz
    rcases hz with hz | hz
    · have hsin : Complex.sin (π * z) ≠ 0 :=
        BetaIrr.Analytic.sin_pi_ne_zero_of_im (ne_of_gt hz)
      have hf' : DifferentiableAt ℂ f z :=
        hup.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      exact (hf'.mul (differentiableAt_ker4 hsin)).differentiableWithinAt
    · have hsin := sin_pi_ne_zero_near_half N hz
      have hre : a < z.re := by
        rw [mem_ball, dist_eq_norm] at hz
        have h1 := Complex.abs_re_le_norm (z - (c : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        have h2 := abs_lt.1 (lt_of_le_of_lt h1 hz)
        linarith [h2.1]
      have hf' : DifferentiableAt ℂ f z := hf.differentiableAt (hopen.mem_nhds hre)
      exact (hf'.mul (differentiableAt_ker4 hsin)).differentiableWithinAt
  -- decay of h at height ≥ 1
  have hdec : ∀ w : ℂ, 1 ≤ w.im → c ≤ w.re → ‖h w‖ ≤ (C0 * (1000000000)) / (1 + w.im) ^ 2 := by
    intro w hw hwr
    have hb := hb0 w (by linarith)
    have hk := norm_ker4_le_of_one_le (one_le_norm_sin_of_im hw)
    have him : (1 + w.im) ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
      have := Complex.abs_im_le_norm w
      have : w.im ≤ ‖w‖ := (le_abs_self _).trans this
      nlinarith
    have hb' : ‖f w‖ ≤ C0 / (1 + w.im) ^ 2 :=
      hb.trans (div_le_div_of_nonneg_left hC0 (by positivity) him)
    simp only [hhdef, norm_mul]
    calc ‖f w‖ * ‖ker4 w‖ ≤ C0 / (1 + w.im) ^ 2 * (1000000000) :=
          mul_le_mul hb' hk (norm_nonneg _) (by positivity)
      _ = C0 * (1000000000) / (1 + w.im) ^ 2 := by ring
  -- integrability on the vertical line
  have hsinL : ∀ y, 1 ≤ ‖Complex.sin (π * vline c y)‖ := fun y =>
    one_le_norm_sin_of_re N (by simp [hc])
  have hLc : Continuous (fun y => h (vline c y)) := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    have hre : a < (vline c y).re := by simp [hc]; linarith
    have hd : DifferentiableAt ℂ h (vline c y) :=
      (hf.differentiableAt (hopen.mem_nhds hre)).mul
        (differentiableAt_ker4 (sin_pi_ne_zero_of_one_le (hsinL y)))
    exact ContinuousAt.comp (g := h) hd.continuousAt (continuous_vline c).continuousAt
  have hLi : Integrable (fun y => h (vline c y)) := by
    refine BetaIrr.Analytic.integrable_of_bound_inv_one_add_sq (C := C0 * (1000000000)) hLc
      (fun y => ?_)
    have hb := (hb0 (vline c y) (by simp [hc]; linarith)).trans
      (div_one_add_norm_sq_le (vline c y) hC0)
    simp only [vline_im] at hb
    simp only [hhdef, norm_mul]
    calc ‖f (vline c y)‖ * ‖ker4 (vline c y)‖ ≤ (C0 * (1 + y ^ 2)⁻¹) * (1000000000) :=
          mul_le_mul hb (norm_ker4_le_of_one_le (hsinL y)) (norm_nonneg _) (by positivity)
      _ = C0 * (1000000000) * (1 + y ^ 2)⁻¹ := by ring
  have hconjh : ∀ z, h ((starRingEnd ℂ) z) = (starRingEnd ℂ) (h z) := by
    intro z; simp only [hhdef, hconj, ker4_conj, map_mul]
  have h2re := integral_vline_eq_two_re c hLi hconjh
  have hrot := ray_rotation (h := h) (c := c) (M := M) (η := η) hM hη (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4) hhol hdec hLi.integrableOn (by simpa [hhdef] using hint)
  -- assemble
  set J := ∫ y in Ioi (0 : ℝ), h (vline c y) with hJ
  set R := ∫ y in Ioi (0 : ℝ), h (c + y * v) * v with hR
  have hJR : J = -I * R := by
    rw [← hrot]; ring_nf; rw [Complex.I_sq]; ring
  have hval : -(1 / (48 * π)) * ∫ y : ℝ, f (vline c y) * ker4 (vline c y) =
      (((((1 / (24 * π) : ℝ) : ℂ) * I) * ∫ y in Ioi (0 : ℝ),
        f ((c : ℂ) + y * v) * ker4 ((c : ℂ) + y * v) * v).re : ℝ) := by
    have e1 : (∫ y : ℝ, f (vline c y) * ker4 (vline c y)) = ∫ y : ℝ, h (vline c y) := rfl
    have e2 : (∫ y in Ioi (0 : ℝ), f ((c : ℂ) + y * v) * ker4 ((c : ℂ) + y * v) * v) = R := rfl
    rw [e1, e2, h2re, hJR]
    have hre1 : (-I * R).re = R.im := by simp
    have hre2 : ((((1 / (24 * π) : ℝ) : ℂ) * I) * R).re = -(1 / (24 * π)) * R.im := by
      simp [Complex.mul_re]
    rw [hre1, hre2]
    push_cast
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hval] at hS
  exact hS

end Beta38.Analytic.CO
