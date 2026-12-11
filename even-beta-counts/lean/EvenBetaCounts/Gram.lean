module

public import EvenBetaCounts.Cancellation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

namespace EvenBetaCounts

open Polynomial MeasureTheory

/-- Evaluating at the distinguished pole of the largest index occurring
in a relation isolates that index after clearing the common denominator. -/
theorem linearIndependent_of_triangular_eval {n : ℕ} (P : Fin n → Polynomial ℝ)
    (z : Fin n → ℝ) (hdiag : ∀ i, (P i).eval (z i) ≠ 0)
    (htri : ∀ i j, i < j → (P i).eval (z j) = 0) : LinearIndependent ℝ P := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let J := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := J.max' hJ
  have hj := Finset.max'_mem J hJ
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hz := congrArg (evalRingHom (z j)) hc
  simp only [map_sum, coe_evalRingHom, eval_smul, smul_eq_mul, eval_zero] at hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hz
  · exact (mul_ne_zero hjc (hdiag j)) hz
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [htri l j h, mul_zero]
    · have hl : c l = 0 := by
        by_contra hn
        have hmem : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        exact (not_lt_of_ge (Finset.le_max' J l hmem)) h
      rw [hl, zero_mul]

/-- One positive point away from the polynomial roots gives a nonempty
open set of positive measure on which the Gram integrand is positive. -/
theorem gram_integral_pos {ι : Type*} [Fintype ι]
    (P : ι → Polynomial ℝ) (hP : LinearIndependent ℝ P)
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (hwp : ∀ x, 0 < x → 0 < w x)
    (hi : ∀ i j, Integrable (fun x ↦ w x * (P i).eval (x^2) * (P j).eval (x^2)))
    (v : ι → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, v i * v j * ∫ x : ℝ, w x * (P i).eval (x^2) * (P j).eval (x^2) := by
  classical
  let p : Polynomial ℝ := ∑ i, v i • P i
  have hp : p ≠ 0 := fun hz ↦ hv (funext ((Fintype.linearIndependent_iff.mp hP) v hz))
  obtain ⟨t, ht, hr⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite (finite_setOfPred_isRoot hp)
  have hr' : p.eval t ≠ 0 := hr
  let f : ℝ → ℝ := fun y ↦ w y * (p.eval (y^2))^2
  let g (i j : ι) (y : ℝ) := (v i * v j) * (w y * (P i).eval (y^2) * (P j).eval (y^2))
  have hg (i j : ι) : Integrable (g i j) := (hi i j).const_mul _
  have he (y : ℝ) : f y = ∑ i, ∑ j, g i j y := by
    have hev : p.eval (y^2) = ∑ i, v i * (P i).eval (y^2) := by
      change evalRingHom (y^2) (∑ i, v i • P i) = _
      simp only [map_sum, coe_evalRingHom, eval_smul, smul_eq_mul]
    rw [show f y = w y * (p.eval (y^2))^2 from rfl, hev, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by dsimp only [g]; ring)
  have hf : f = fun y ↦ ∑ i, ∑ j, g i j y := funext he
  have hfi : Integrable f := by
    rw [hf]
    exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hg i j))
  have hfcont : Continuous f := hw.mul ((p.continuous.comp (continuous_id.pow 2)).pow 2)
  have hpos : 0 < ∫ y, f y := by
    refine (integral_pos_iff_support_of_nonneg (fun y ↦ mul_nonneg (hw₀ y) (sq_nonneg _)) hfi).mpr ?_
    let U : Set ℝ := {y | 0 < f y}
    have hU : IsOpen U := isOpen_lt continuous_const hfcont
    have ht' : 0 < t := ht
    have hne : U.Nonempty := by
      refine ⟨Real.sqrt t, ?_⟩
      change 0 < w (Real.sqrt t) * (p.eval ((Real.sqrt t)^2))^2
      rw [Real.sq_sqrt ht'.le]
      exact mul_pos (hwp _ (Real.sqrt_pos.mpr ht')) (sq_pos_of_ne_zero hr')
    exact measure_pos_of_superset (fun _ hy ↦ (show 0 < f _ from hy).ne')
      (hU.measure_pos volume hne).ne'
  rw [hf, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hg i j))] at hpos
  simp_rw [integral_finsetSum _ (fun j _ ↦ hg _ j), g, integral_const_mul] at hpos
  exact hpos

/-- Prescribe the last coordinate of a rational matrix with nondegenerate
quadratic form, then make the solution integral by clearing denominators. -/
theorem exists_integer_gram_seed {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hM : ∀ v : Fin (n+1) → ℝ, v ≠ 0 →
      (∑ i, ∑ j, v i * v j * (M i j : ℝ)) ≠ 0) :
    ∃ c : Fin (n+1) → ℤ, (∀ i : Fin n, M.mulVec (fun j ↦ (c j : ℚ)) i.castSucc = 0) ∧
      M.mulVec (fun j ↦ (c j : ℚ)) (Fin.last n) ≠ 0 := by
  classical
  have hker (u : Fin (n+1) → ℚ) (hu : M.mulVec u = 0) : u = 0 := by
    by_contra hne
    let v : Fin (n+1) → ℝ := fun i ↦ (u i : ℝ)
    have hv : v ≠ 0 := by
      intro h
      apply hne
      funext i
      have hi : (u i : ℝ) = 0 := congrFun h i
      exact Rat.cast_injective (hi.trans Rat.cast_zero.symm)
    apply hM v hv
    apply Finset.sum_eq_zero
    intro i _
    have hi : ∑ j, M i j * u j = 0 := congrFun hu i
    have hi' : ∑ j, (M i j : ℝ) * v j = 0 := by
      dsimp only [v]
      exact_mod_cast hi
    have h (j : Fin (n+1)) : v i * v j * (M i j : ℝ) = v i * ((M i j : ℝ) * v j) := by ring
    simp only [h, ← Finset.mul_sum, hi', mul_zero]
  have hInj : Function.Injective M.mulVec := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)
  let e : Fin (n+1) → ℚ := Pi.single (Fin.last n) 1
  let y : Fin (n+1) → ℚ := M⁻¹.mulVec e
  have hy : M.mulVec y = e := by
    rw [show y = M⁻¹.mulVec e from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
      Matrix.one_mulVec]
  obtain ⟨D, hD, c, hc⟩ := exists_commonDenominator y
  have hc' (j : Fin (n+1)) : (c j : ℚ) = (D : ℚ) * y j := by exact_mod_cast hc j
  have hcy (i : Fin (n+1)) : M.mulVec (fun j ↦ (c j : ℚ)) i = (D : ℚ) * e i := by
    have hi : ∑ j, M i j * y j = e i := congrFun hy i
    change ∑ j, M i j * (c j : ℚ) = _
    rw [← hi, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [hc']; ring)
  refine ⟨c, ?_, ?_⟩
  · intro i
    rw [hcy, show e i.castSucc = 0 from Pi.single_eq_of_ne i.castSucc_lt_last.ne _, mul_zero]
  · rw [hcy, show e (Fin.last n) = 1 from Pi.single_eq_same _ _, mul_one]
    exact Nat.cast_ne_zero.mpr hD.ne'

end EvenBetaCounts
