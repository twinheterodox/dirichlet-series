module

public import ShiftedEvenBeta.Midpoint
public import ShiftedEvenBeta.Triangular

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

variable {k m a : ℕ}

def rowPoly (m : ℕ) (i : Fin (k+1)) := kernelPoly (k+1) m (oddBase i)

theorem mirror_row (m : ℕ) (i : Fin (k+1)) : mirror (rowPoly m i) = rowPoly m i :=
  mirror_kernel (oddBase_odd i) (oddBase_le i) m

theorem gram_limit (hm : Odd m) (hdeg : 5 * (m * oddTotientSum (k+1)) < a)
    (i j : Fin (k+1)) {c : Pole 1 → Fin a → ℚ}
    (hc : IsPoleExpansion (k+1) m a 1 (rowPoly m j) c) :
    LineLimit (fun y ↦ lineWeight (k+1) m a y * realLine (rowPoly m i) y * realLine (rowPoly m j) y)
      (-2 * Real.pi * (rowConstant m (oddBase i) c : ℝ)) := by
  let P := gramNumerator (k+1) m a (oddBase i) (rowPoly m j)
  have hw : (rowPoly m j).natDegree ≤ weightDegree (k+1) m := kernel_degree ..
  have hP : P.degree < (↑((1+1)*a) : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    rw [Nat.mul_comm]
    exact gram_degree hdeg hw (oddBase i)
  obtain ⟨d, hd⟩ := exists_partial_fraction_numerators _ (polePoint_injective 1) P hP
  have ha : 0 < a := by omega
  have hB : 0 < k+1 := Nat.succ_pos _
  have he := mirror_gram hB (oddBase_odd i) (oddBase_le i) (mirror_row m j) m a
  have hr := gram_residue hB hm (oddBase_odd i) (oddBase_le i) ha (mirror_row m j) hc hd
  refine (midpoint_limit he hd ha).congr ?_ (by rw [hr])
  intro y
  have h : onLine y P / onLine y (denominator a 1) =
      ((lineWeight (k+1) m a y * realLine (rowPoly m i) y * realLine (rowPoly m j) y : ℝ) : ℂ) := by
    have hC (q : ℚ) : onLine y (C q) = (q : ℂ) := by
      change (C q).eval₂ (Rat.castHom ℂ) _ = _
      rw [eval₂_C]; rfl
    rw [line_denominator]
    dsimp only [P, gramNumerator, lineWeight]
    push_cast
    rw [line_real (mirror_outer hB), line_real (mirror_row m i), line_real (mirror_row m j)]
    simp only [rowPoly, map_mul, map_pow, hC]
    ring
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

def combination (m : ℕ) (v : Fin (k+1) → ℚ) := ∑ i, v i • rowPoly m i

theorem mirror_combination (m : ℕ) (v : Fin (k+1) → ℚ) :
    mirror (combination m v) = combination m v := by
  simp only [combination, smul_eq_C_mul, map_sum, map_mul, mirror_C, mirror_row]

theorem combination_eval (m : ℕ) (v : Fin (k+1) → ℚ) (y : ℝ) :
    realLine (combination m v) y = ∑ i, (v i : ℝ) * realLine (rowPoly m i) y := by
  have hC (q : ℚ) : onLine y (C q) = (q : ℂ) := by
    change (C q).eval₂ (Rat.castHom ℂ) _ = _
    rw [eval₂_C]; rfl
  simp only [combination, realLine, smul_eq_C_mul, map_sum, map_mul, hC,
    Complex.re_sum, Complex.mul_re, Complex.ratCast_im, Complex.ratCast_re, zero_mul, sub_zero]

theorem exists_regular {P : ℚ[X]} (hp : P ≠ 0) (he : mirror P = P) :
    ∃ y : ℝ, 0 < y ∧ realLine P y ≠ 0 := by
  have hinj : Function.Injective (verticalLine (-1)) := by
    intro x y h
    simpa [verticalLine] using congrArg Complex.im h
  have hp' : P.map (Rat.castHom ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  obtain ⟨y, hy, hn⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite
    ((finite_setOfPred_isRoot hp').preimage hinj.injOn)
  refine ⟨y, hy, fun hz ↦ hn ?_⟩
  change (P.map (Rat.castHom ℂ)).eval (verticalLine (-1) y) = 0
  rw [eval_map]
  change onLine y P = 0
  rw [← line_real he, hz, Complex.ofReal_zero]

def gramRows (m : ℕ) (c : Fin (k+1) → Pole 1 → Fin a → ℚ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  fun i j ↦ rowConstant m (oddBase i) (c j)

/-- On the midpoint line a rational combination gives a real polynomial
value. Its square has positive integral after orienting the common weight. -/
theorem gram_nondegenerate (hm : Odd m) (hdeg : 5 * (m * oddTotientSum (k+1)) < a)
    (c : Fin (k+1) → Pole 1 → Fin a → ℚ)
    (hc : ∀ j, IsPoleExpansion (k+1) m a 1 (rowPoly m j) (c j))
    (v : Fin (k+1) → ℚ) (hv : v ≠ 0) :
    (∑ i, ∑ j, (v i : ℝ) * (v j : ℝ) * (gramRows m c i j : ℝ)) ≠ 0 := by
  have hp : combination m v ≠ 0 :=
    fun hz ↦ hv (funext ((Fintype.linearIndependent_iff.mp (independent_kernels k hm.pos)) v hz))
  obtain ⟨t, ht, hr⟩ := exists_regular hp (mirror_combination m v)
  let w := lineWeight (k+1) m a
  have h : LineLimit (fun y ↦ w 1 * w y * (realLine (combination m v) y)^2)
      (w 1 * (-2 * Real.pi) * ∑ i, ∑ j, (v i : ℝ) * (v j : ℝ) * (gramRows m c i j : ℝ)) := by
    refine ((LineLimit.sum univ fun i _ ↦ LineLimit.sum univ fun j _ ↦
      (gram_limit hm hdeg i j (hc j)).const_mul ((v i : ℝ) * (v j : ℝ))).const_mul (w 1)).congr ?_ ?_
    · intro y
      rw [pow_two (realLine _ _), combination_eval, sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      dsimp [w]
      ring
    · simp only [mul_sum, gramRows]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hw := weight_sign (Nat.succ_pos k) m a
  have hpos := h.pos (fun y ↦ mul_nonneg (hw y).le (sq_nonneg _)) ht
    (mul_pos (hw t) (sq_pos_of_ne_zero hr))
  exact right_ne_zero_of_mul hpos.ne'

end
end ShiftedEvenBeta
