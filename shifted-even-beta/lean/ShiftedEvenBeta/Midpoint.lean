module

public import ShiftedEvenBeta.Residue
public import ShiftedEvenBeta.BaseBound

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
open scoped ComplexConjugate
noncomputable section

variable {B b m a : ℕ}

def onLine (y : ℝ) : ℚ[X] →+* ℂ := eval₂RingHom (Rat.castHom ℂ) (verticalLine (-1) y)

def realLine (P : ℚ[X]) (y : ℝ) : ℝ := (onLine y P).re

theorem line_real {P : ℚ[X]} (hp : mirror P = P) (y : ℝ) :
    (realLine P y : ℂ) = onLine y P := by
  have hc : conj (onLine y P) = onLine y P := by
    have hh : (starRingEnd ℂ).comp (Rat.castHom ℂ) = Rat.castHom ℂ := Subsingleton.elim _ _
    change conj (P.eval₂ (Rat.castHom ℂ) (verticalLine (-1) y)) = _
    conv_rhs => rw [← hp]
    change _ = (P.comp (C (-2) - X)).eval₂ (Rat.castHom ℂ) (verticalLine (-1) y)
    rw [hom_eval₂, hh, eval₂_comp, eval₂_sub, eval₂_C, eval₂_X]
    congr 1
    simp [verticalLine]
    ring
  have hh := congrArg Complex.im hc
  simp only [Complex.conj_im] at hh
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem line_denominator (a : ℕ) (y : ℝ) :
    onLine y (denominator a 1) = (((-1-y^2)^a : ℝ) : ℂ) := by
  change (denominator a 1).eval₂ (Rat.castHom ℂ) (verticalLine (-1) y) = _
  simp only [denominator, eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X,
    prod_range_succ, prod_range_zero, one_mul, Complex.ofReal_pow]
  rw [← mul_pow]
  congr 1
  norm_num [verticalLine]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- With the central factors removed, even at y = 0 the outer factors
are nonzero. Their real parts are separated from zero by the block index. -/
theorem outer_ne (B : ℕ) (y : ℝ) : onLine y (outer B) ≠ 0 := by
  change (outer B).eval₂ (Rat.castHom ℂ) (verticalLine (-1) y) ≠ 0
  simp only [outer, eval₂_finsetProd, eval₂_add, eval₂_X, eval₂_C, Rat.coe_castHom]
  refine prod_ne_zero_iff.mpr fun d hd ↦ prod_ne_zero_iff.mpr fun v hv ↦
    prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hd0 := (mem_denominators.mp hd).1.pos
  have hv0 := (mem_classes.mp hv).2.1.pos
  have h₁ : 0 < (v : ℝ)/d := by positivity
  have h₂ : (v : ℝ)/d < 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast (mem_classes.mp hv).1)
  intro he
  have hh := congrArg Complex.re he
  rw [Complex.add_re, Complex.ratCast_re, Complex.zero_re] at hh
  simp only [verticalLine, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im,
    Complex.ofReal_re, neg_zero, add_zero] at hh
  push_cast at hh
  have hj2 := (mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hj2 with hj' | hj'
  · have : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    linarith
  · have : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    linarith

def lineWeight (B m a : ℕ) (y : ℝ) : ℝ :=
  (normalization B m a 1 : ℝ) * realLine (outer B) y ^ m / (-1-y^2)^a

theorem weight_sign (hB : 0 < B) (m a : ℕ) (y : ℝ) :
    0 < lineWeight B m a 1 * lineWeight B m a y := by
  let w := lineWeight B m a
  have hd (t : ℝ) : (-1-t^2)^a ≠ 0 := pow_ne_zero _ (by nlinarith [sq_nonneg t])
  have hn (t : ℝ) : w t ≠ 0 := by
    have h₁ : (normalization B m a 1 : ℝ) ≠ 0 := by exact_mod_cast (normalization_pos B m a 1).ne'
    have h₂ : realLine (outer B) t ≠ 0 := by
      intro he
      apply outer_ne B t
      rw [← line_real (mirror_outer hB), he, Complex.ofReal_zero]
    exact div_ne_zero (mul_ne_zero h₁ (pow_ne_zero _ h₂)) (hd t)
  have hw : Continuous w := by
    have h : Continuous (realLine (outer B)) :=
      Complex.continuous_re.comp (((outer B).continuous_eval₂ _).comp (continuous_verticalLine _))
    exact (continuous_const.mul (h.pow m)).div (by fun_prop) hd
  have h (s t : ℝ) (hs : w s < 0) (ht : 0 < w t) : False := by
    obtain ⟨z, _, he⟩ := isPreconnected_univ.intermediate_value₂
      (Set.mem_univ s) (Set.mem_univ t)
      hw.continuousOn (continuous_const (y := (0 : ℝ))).continuousOn hs.le ht.le
    exact hn z he
  rcases lt_or_gt_of_ne (hn 1) with h₁ | h₁ <;> rcases lt_or_gt_of_ne (hn y) with h₂ | h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact (h 1 y h₁ h₂).elim
  · exact (h y 1 h₂ h₁).elim
  · exact mul_pos h₁ h₂

theorem part_limit (u : Fin a → ℚ) (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    LineLimit (fun y ↦ (∑ j, (u j : ℂ) / (verticalLine x y)^(a-j.val)).re)
      ((u (topIndex ha) : ℝ) * (if 0 < x then Real.pi else -Real.pi)) := by
  have h (j : Fin a) : LineLimit (poleOnLine x (a-j.val))
      (if a-j.val = 1 then (if 0 < x then Real.pi else -Real.pi) else 0) :=
    ⟨continuous_poleOnLine hx _, tendsto_poleOnLine_integral hx (Nat.sub_pos_of_lt j.isLt)⟩
  refine (LineLimit.sum univ (fun j _ ↦ (h j).const_mul (u j : ℝ))).congr ?_ ?_
  · intro y
    simp only [div_eq_mul_inv, ← inv_pow, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, sub_zero, poleOnLine]
  · rw [sum_eq_single_of_mem (topIndex ha) (mem_univ _)]
    · rw [ite_eq_left (show a-(topIndex ha).val = 1 by dsimp [topIndex]; omega)]
    · intro j _ hj
      rw [ite_eq_right (show a-j.val ≠ 1 by intro h'; apply hj; ext; dsimp [topIndex]; omega), mul_zero]

theorem midpoint_limit {P : ℚ[X]} (hp : mirror P = P) {d : Pole 1 → Fin a → ℚ}
    (hd : Expands P d) (ha : 0 < a) :
    LineLimit (fun y ↦ (onLine y P / onLine y (denominator a 1)).re)
      (-2 * Real.pi * (d 0 (topIndex ha) : ℝ)) := by
  have hr := Expands.reflect odd_one hd
  rw [Nat.cast_one, mul_one, show P.comp (C (-2) - X) = P from hp] at hr
  have he : d 1 (topIndex ha) = (-1:ℚ)^(a-(topIndex ha).val) * d 0 (topIndex ha) :=
    congrFun (congrFun (Expands.unique hd hr) 1) _
  rw [show a-(topIndex ha).val = 1 by dsimp [topIndex]; omega, pow_one, neg_one_mul] at he
  refine ((part_limit (d 0) ha (by norm_num : (-1:ℝ) ≠ 0)).add
    (part_limit (d 1) ha (by norm_num : (1:ℝ) ≠ 0))).congr ?_ ?_
  · intro y
    have h₀ : verticalLine (-1) y - (polePoint (0 : Pole 1) : ℂ) = verticalLine (-1) y := by
      simp [polePoint]
    have h₁ : verticalLine (-1) y - (polePoint (1 : Pole 1) : ℂ) = verticalLine 1 y := by
      norm_num [verticalLine, polePoint]
      ring
    have h (i : Pole 1) : verticalLine (-1) y - (polePoint i : ℂ) ≠ 0 := by
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Pole 1) = 0 from rfl, h₀]
        exact line_ne_zero (by norm_num) _
      · rw [show (⟨1, by decide⟩ : Pole 1) = 1 from rfl, h₁]
        exact line_ne_zero one_ne_zero _
    have hv := hd.eval _ h
    rw [Fin.sum_univ_two, h₀, h₁] at hv
    exact (congrArg Complex.re hv).symm
  · rw [he]
    norm_num
    ring

end
end ShiftedEvenBeta
