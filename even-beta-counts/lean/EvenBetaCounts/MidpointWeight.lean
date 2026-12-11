module

public import EvenBetaCounts.MidpointRows

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory Finset Polynomial
open scoped Topology

noncomputable section

open scoped ComplexConjugate

def verticalNumerator (B r : ℕ) (y : ℝ) : ℂ :=
  (numerator B r 1).eval₂ (Rat.castHom ℂ) (verticalLine (-2) y)

theorem verticalNumerator_neg (B r : ℕ) (y : ℝ) :
    verticalNumerator B r (-y) = -verticalNumerator B r y := by
  have he : (numerator B r 1).comp (C (-4) - X) = -(numerator B r 1) := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change eval t _ = eval t _
    simpa [eval_comp] using numerator_reflect B r 1 t
  have h := congrArg (eval₂ (Rat.castHom ℂ) (verticalLine (-2) y)) he
  rw [eval₂_comp, eval₂_sub, eval₂_C, eval₂_X, eval₂_neg] at h
  have ha : (Rat.castHom ℂ) (-4) - verticalLine (-2) y = verticalLine (-2) (-y) := by
    simp [verticalLine]
    ring
  rw [ha] at h
  exact h

theorem verticalNumerator_re (B r : ℕ) (y : ℝ) : (verticalNumerator B r y).re = 0 := by
  have hc : conj (verticalNumerator B r y) = verticalNumerator B r (-y) := by
    have hh : (starRingEnd ℂ).comp (Rat.castHom ℂ) = Rat.castHom ℂ := Subsingleton.elim _ _
    unfold verticalNumerator
    rw [hom_eval₂, hh]
    simp [verticalLine, map_ofNat]
  rw [verticalNumerator_neg] at hc
  have hh := congrArg Complex.re hc
  simp only [Complex.conj_re, Complex.neg_re] at hh
  linarith

theorem verticalNumerator_ne_zero (B r : ℕ) {y : ℝ} (hy : y ≠ 0) :
    verticalNumerator B r y ≠ 0 := by
  have h (q : ℚ) : verticalLine (-2) y + (Rat.castHom ℂ) q ≠ 0 := by
    intro he
    apply hy
    simpa [verticalLine] using congrArg Complex.im he
  simp only [verticalNumerator, numerator, eval₂_mul, eval₂_finsetProd, eval₂_add, eval₂_X, eval₂_C]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ h _)
    (prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun _ _ ↦
      prod_ne_zero_iff.mpr fun _ _ ↦ h _)

theorem verticalDenominator_eq (S : ℕ) (y : ℝ) :
    (denominator S 1).eval₂ (Rat.castHom ℂ) (verticalLine (-2) y) =
      (((-4-y^2)^S : ℝ) : ℂ) := by
  simp only [denominator, eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X,
    prod_range_succ, prod_range_zero, one_mul, Complex.ofReal_pow]
  rw [← mul_pow]
  congr 1
  norm_num [verticalLine]
  ring_nf
  simp [Complex.I_sq]
  ring

def midpointWeight (B r S : ℕ) (y : ℝ) : ℝ :=
  (normalization B r S 1 : ℝ) * y * (verticalNumerator B r y).im / (-4-y^2)^S /
    (kernelDenominator B).eval₂ (Int.castRingHom ℝ) (y^2)

theorem midpointWeight_neg (B r S : ℕ) (y : ℝ) :
    midpointWeight B r S (-y) = midpointWeight B r S y := by
  simp [midpointWeight, verticalNumerator_neg]

theorem midpointWeight_ne_zero (B r S : ℕ) {y : ℝ} (hy : y ≠ 0) :
    midpointWeight B r S y ≠ 0 := by
  have h₁ : (normalization B r S 1 : ℝ) ≠ 0 := by
    have := normalizer_pos B (2*r+4)
    unfold normalization
    positivity
  have h₂ : (verticalNumerator B r y).im ≠ 0 := by
    intro he
    exact verticalNumerator_ne_zero B r hy (Complex.ext (verticalNumerator_re B r y) he)
  have h₃ : -4-y^2 ≠ 0 := by nlinarith [sq_nonneg y]
  exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero h₁ hy) h₂) (pow_ne_zero S h₃))
    (kernelDenominator_pos (sq_nonneg y)).ne'

theorem continuous_midpointWeight (B r S : ℕ) : Continuous (midpointWeight B r S) := by
  have hn : Continuous (verticalNumerator B r) :=
    ((numerator B r 1).continuous_eval₂ _).comp (continuous_verticalLine _)
  refine Continuous.div (Continuous.div ((continuous_const.mul continuous_id).mul
    (Complex.continuous_im.comp hn)) (by fun_prop) ?_)
    (((kernelDenominator B).continuous_eval₂ _).comp (continuous_id.pow 2))
    (fun y ↦ (kernelDenominator_pos (sq_nonneg y)).ne')
  intro y
  exact pow_ne_zero S (by nlinarith [sq_nonneg y] : -4-y^2 ≠ 0)

/-- Multiplication by the weight at 1 fixes the orientation of the vertical line. -/
theorem midpointWeight_same_sign (B r S : ℕ) {y : ℝ} (hy : 0 < y) :
    0 < midpointWeight B r S 1 * midpointWeight B r S y := by
  let w := midpointWeight B r S
  have hw := continuous_midpointWeight B r S
  have hn (x : ℝ) (hx : 0 < x) : w x ≠ 0 := midpointWeight_ne_zero B r S hx.ne'
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : w a < 0) (hb' : 0 < w b) : False := by
    obtain ⟨z, hz, he⟩ := isPreconnected_Ioi.intermediate_value₂
      (show a ∈ Set.Ioi (0 : ℝ) from ha) (show b ∈ Set.Ioi (0 : ℝ) from hb)
      hw.continuousOn (continuous_const (y := (0 : ℝ))).continuousOn ha'.le hb'.le
    exact hn z hz he
  rcases lt_or_gt_of_ne (hn 1 one_pos) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hn y hy) with h₂ | h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact (h 1 y one_pos hy h₁ h₂).elim
  · exact (h y 1 hy one_pos h₂ h₁).elim
  · exact mul_pos h₁ h₂

theorem midpointWeight_nonneg (B r S : ℕ) (y : ℝ) :
    0 ≤ midpointWeight B r S 1 * midpointWeight B r S y := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [← midpointWeight_neg B r S y]
    exact (midpointWeight_same_sign B r S (neg_pos.mpr h)).le
  · simp [midpointWeight]
  · exact (midpointWeight_same_sign B r S h).le

theorem midpointValue_eval {B r S : ℕ} {W : Polynomial ℤ}
    {c : Pole 1 → Fin S → ℚ} (hc : IsPoleExpansion B r S 1 (W.map (Int.castRingHom ℚ)) c)
    (y : ℝ) :
    midpointValue c y =
      (normalization B r S 1 : ℂ) * W.eval₂ (Int.castRingHom ℂ) (-2 + I * y) *
      verticalNumerator B r y / (((-4-y^2)^S : ℝ) : ℂ) := by
  have h₀ : verticalLine (-2) y - (polePoint (0 : Pole 1) : ℂ) = verticalLine (-2) y := by
    simp [polePoint]
  have h₁ : verticalLine (-2) y - (polePoint (1 : Pole 1) : ℂ) = verticalLine 2 y := by
    norm_num [verticalLine, polePoint]
    ring
  have ht (i : Pole 1) : verticalLine (-2) y - (polePoint i : ℂ) ≠ 0 := by
    fin_cases i
    · exact h₀.symm ▸ line_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) y
    · exact h₁.symm ▸ line_ne_zero (by norm_num : (2 : ℝ) ≠ 0) y
  have h := poleExpansion_eval hc _ ht
  have hm : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [eval₂_map, hm, verticalDenominator_eq, Fin.sum_univ_two] at h
  have hv : verticalLine (-2) y = -2 + I * y := by simp [verticalLine, mul_comm]
  simp only [h₀, h₁, div_eq_mul_inv, ← inv_pow] at h
  unfold midpointValue polePart verticalNumerator
  rw [← hv, div_eq_mul_inv]
  exact h.symm

def kernelPoly (B : ℕ) (i : Fin B) : Polynomial ℝ :=
  (kernelNumerator B (i.val+1)).map (Int.castRingHom ℝ)

theorem gram_lineLimit {B r S : ℕ} (i j : Fin B)
    {c : Pole 1 → Fin S → ℚ} (hc : IsPoleExpansion B r S 1
      ((kernelMultiplier B (j.val+1) 1).map (Int.castRingHom ℚ)) c) :
    LineLimit (fun y ↦ midpointWeight B r S y *
      (kernelPoly B i).eval (y^2) * (kernelPoly B j).eval (y^2))
      (2 * Real.pi * (rowConstant (i.val+1) c : ℝ)) := by
  refine (midpoint_gridKernel_lineLimit (Nat.succ_pos _) i.isLt hc).congr ?_ rfl
  intro y
  rw [midpointValue_eval hc, kernelMultiplier_midpoint (Nat.succ_pos _) j.isLt,
    gridKernel_eq (Nat.succ_pos _) i.isLt]
  have hp : (((kernelPoly B j).eval (y^2) : ℝ) : ℂ) =
      (kernelNumerator B (j.val+1)).eval₂ (Int.castRingHom ℂ) ((y : ℂ)^2) := by
    unfold kernelPoly
    rw [eval_map]
    change ofRealHom _ = _
    rw [hom_eval₂, show ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _, map_pow]
    rfl
  rw [← hp, ← Complex.ofReal_ratCast, ← show (kernelPoly B i).eval (y^2) =
      (kernelNumerator B (i.val+1)).eval₂ (Int.castRingHom ℝ) (y^2) by rw [kernelPoly, eval_map]]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, midpointWeight]
  ring

end

end EvenBetaCounts
