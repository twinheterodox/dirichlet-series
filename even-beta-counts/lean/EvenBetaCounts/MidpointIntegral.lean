module

public import EvenBetaCounts.Gram
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory
open scoped Topology

noncomputable def verticalLine (a y : ℝ) : ℂ := (a : ℂ) + (y : ℂ) * I

theorem line_ne_zero {a : ℝ} (ha : a ≠ 0) (y : ℝ) : verticalLine a y ≠ 0 := by
  intro h
  apply ha
  simpa [verticalLine, Complex.add_re, Complex.mul_I_re] using congrArg Complex.re h

private theorem hasDerivAt_line (a y : ℝ) : HasDerivAt (verticalLine a) I y := by
  unfold verticalLine
  simpa only [id_eq, Complex.ofReal_one, one_mul] using
    (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (a : ℂ)

noncomputable def poleOnLine (a : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ((verticalLine a y)⁻¹ ^ k).re

theorem continuous_poleOnLine {a : ℝ} (ha : a ≠ 0) (k : ℕ) : Continuous (poleOnLine a k) := by
  have h : Continuous (verticalLine a) := continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_line a y).continuousAt
  exact Complex.continuous_re.comp ((h.inv₀ (line_ne_zero ha)).pow k)

private theorem pow_inv_line_tendsto_zero (a : ℝ) {k : ℕ} (hk : 0 < k) (sgn : ℝ)
    (hs : sgn = 1 ∨ sgn = -1) : Tendsto (fun T : ℝ ↦ (verticalLine a (sgn*T))⁻¹ ^ k) atTop (𝓝 0) := by
  have he : ∀ T : ℝ, 0 ≤ T → T ≤ ‖verticalLine a (sgn*T)‖ := by
    intro T hT
    apply (sq_le_sq₀ hT (norm_nonneg _)).mp
    rw [Complex.sq_norm, verticalLine, Complex.normSq_add_mul_I]
    rcases hs with rfl | rfl <;> nlinarith only [sq_nonneg a]
  have htop : Tendsto (fun T : ℝ ↦ ‖verticalLine a (sgn*T)‖) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono he) tendsto_id
  have hlim : Tendsto (fun T : ℝ ↦ ‖verticalLine a (sgn*T)‖⁻¹) atTop (𝓝 0) := htop.inv_tendsto_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_pow, norm_inv, norm_zero, zero_pow hk.ne'] using hlim.pow k

/-- The simple pole contributes ±π according to which side of the line
it is on; all higher orders have vanishing boundary terms. -/
theorem tendsto_poleOnLine_integral {a : ℝ} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, poleOnLine a k y) atTop
      (𝓝 (if k = 1 then (if 0 < a then Real.pi else -Real.pi) else 0)) := by
  by_cases h : k = 1
  · subst k
    simp only [ite_true]
    let A (y : ℝ) := (a / |a|) * Real.arctan (y / |a|)
    have hap : 0 < |a| := abs_pos.mpr ha
    have hA (y : ℝ) : HasDerivAt A (poleOnLine a 1 y) y := by
      have hd := ((Real.hasDerivAt_arctan (y / |a|)).comp y ((hasDerivAt_id y).div_const |a|)).const_mul (a / |a|)
      apply hd.congr_deriv
      simp only [poleOnLine, pow_one, Complex.inv_re, verticalLine, Complex.normSq_add_mul_I,
        Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.ofReal_re]
      have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
      have hnz : 1 + (y / |a|) ^ 2 ≠ 0 := by positivity
      have hnz' : a ^ 2 + y ^ 2 ≠ 0 := by positivity
      have he : (1 + (y / |a|)^2) * |a|^2 = a^2 + y^2 := by
        calc
          _ = |a|^2 + y^2 := by field_simp
          _ = _ := by rw [hsq]
      rw [← he]
      field_simp
    have hInt (T : ℝ) : (∫ y in -T..T, poleOnLine a 1 y) = A T - A (-T) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hA y)
        ((continuous_poleOnLine ha _).intervalIntegrable _ _)
    have hdiv : Tendsto (fun T : ℝ ↦ T / |a|) atTop atTop := tendsto_id.atTop_div_const hap
    have hArc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    have hlim := ((hArc.const_mul (a / |a|)).sub ((hArc.const_mul (a / |a|)).neg))
    have H : Tendsto (fun T : ℝ ↦ ∫ y in -T..T, poleOnLine a 1 y) atTop (𝓝 ((a / |a|) * Real.pi)) := by
      rw [show (a / |a|) * Real.pi = (a / |a|) * (Real.pi / 2) - -((a / |a|) * (Real.pi / 2)) by ring]
      refine hlim.congr fun T ↦ ?_
      rw [hInt]
      simp only [A, Function.comp_apply, neg_div, Real.arctan_neg, mul_neg]
    by_cases hpos : 0 < a
    · simpa [hpos, abs_of_pos hpos, div_self ha] using H
    · have hn : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      simpa [hpos, abs_of_neg hn, div_neg, div_self ha] using H
  · let m := k - 1
    have hmpos : 0 < m := by dsimp [m]; omega
    let A (y : ℝ) : ℂ := -(verticalLine a y)⁻¹ ^ m / ((m : ℂ) * I)
    have hA (y : ℝ) : HasDerivAt A ((verticalLine a y)⁻¹ ^ k) y := by
      have hz := line_ne_zero ha y
      have hd := (((hasDerivAt_line a y).fun_inv hz).fun_pow m).neg.div_const ((m : ℂ) * I)
      apply hd.congr_deriv
      have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
      have hs : m - 1 + 2 = k := by dsimp [m] at *; omega
      rw [← hs, pow_add, inv_pow]
      field_simp [hmc, Complex.I_ne_zero, hz]
    have hAr (y : ℝ) : HasDerivAt (fun z ↦ (A z).re) (poleOnLine a k y) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hA y)
    have hInt (T : ℝ) : (∫ y in -T..T, poleOnLine a k y) = (A T).re - (A (-T)).re :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hAr y)
        ((continuous_poleOnLine ha _).intervalIntegrable _ _)
    have H (s : ℝ) (hs : s = 1 ∨ s = -1) : Tendsto (fun T : ℝ ↦ (A (s*T)).re) atTop (𝓝 0) := by
      have hh := ((pow_inv_line_tendsto_zero a hmpos s hs).neg).div_const ((m : ℂ) * I)
      simp only [neg_zero, zero_div] at hh
      exact (Complex.continuous_re.tendsto 0).comp hh
    simp only [h, ite_false]
    have hp := H 1 (Or.inl rfl)
    have hn := H (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hp hn
    have hh := hp.sub hn
    simp only [sub_zero] at hh
    exact hh.congr (fun T ↦ (hInt T).symm)

/-- The real part of a finite partial fraction expansion can be integrated
termwise. This is the limit needed on the midpoint line. -/
theorem tendsto_midpoint_partial_fractions {ι : Type*} (s : Finset ι)
    (a c : ι → ℝ) (k : ι → ℕ) (ha : ∀ i ∈ s, a i ≠ 0) (hk : ∀ i ∈ s, 0 < k i) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, ∑ i ∈ s, c i * poleOnLine (a i) (k i) y) atTop
      (𝓝 (∑ i ∈ s, c i * (if k i = 1 then (if 0 < a i then Real.pi else -Real.pi) else 0))) := by
  have h := tendsto_finsetSum s fun i hi ↦ (tendsto_poleOnLine_integral (ha i hi) (hk i hi)).const_mul (c i)
  refine h.congr fun T ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦
      ((continuous_poleOnLine (ha i hi) (k i)).const_mul (c i)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl (fun i _ ↦ (intervalIntegral.integral_const_mul (c i) _).symm)

end EvenBetaCounts
