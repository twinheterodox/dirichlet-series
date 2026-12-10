module

public import EvenBeta.ReflectedTaylor
public import EvenBeta.RowHeight
import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-! The Taylor coefficient of the row tested at the reflected solution
agrees with the scalar product of the exact rational row and its initial
values. The same row applies to arbitrary rational initial data. -/

namespace EvenBeta

open PowerSeries
open scoped Polynomial

/-- The rational row of normalized derivatives at `-1`. -/
noncomputable def rationalRow {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p col k : ℕ) : ℚ :=
  rowProductCoeff (d := a + h) (shiftedRowCoeff c M p) col k

theorem rationalRow_eq_coeff {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p col k : ℕ) :
    rationalRow (h := h) c M p col k =
      coeff k (localRowProduct
        (fun i : Fin (a + h + 1) ↦ (derivativeRow c M p i).comp (Polynomial.X - 1)) col) :=
  (coeff_localRowProduct _ _ _).symm

/-- The row polynomial combination in the local coordinate for arbitrary
initial values, prior to adding the finite correction. -/
noncomputable def formalRowValue {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) (x : Fin (a + h + 1) → ℚ) : PowerSeries ℚ :=
  ∑ i : Fin (a + h + 1), (((derivativeRow c M p i).comp (Polynomial.X - 1)).map
    (Int.castRingHom ℚ) : ℚ[X]) * solutionWithInitial x i

theorem coeff_formalRowValue {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p k : ℕ) (x : Fin (a + h + 1) → ℚ) :
    coeff k (formalRowValue c M p x) =
      ∑ j : Fin (a + h + 1), rationalRow (h := h) c M p j k * x j := by
  have he : formalRowValue c M p x = ∑ j : Fin (a + h + 1), C (x j) * localRowProduct
      (fun i : Fin (a + h + 1) ↦ (derivativeRow c M p i).comp (Polynomial.X - 1)) j := by
    simp only [formalRowValue, solutionWithInitial, localRowProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp only [fundamentalSeries]
    ring
  rw [he, map_sum]
  simp only [coeff_C_mul, rationalRow_eq_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem analyticTaylor_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {x : ℝ} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    analyticTaylor x (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, analyticTaylor x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [seriesAt_apply] using analyticTaylor_polynomial x (0 : ℝ[X])
  | insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, AnalyticAt ℝ (f j) x := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have ha : AnalyticAt ℝ (fun z ↦ ∑ j ∈ s, f j z) x := Finset.analyticAt_fun_sum s hs'
    simp only [Finset.sum_insert hi]
    rw [analyticTaylor_add (f := f i) (g := fun z ↦ ∑ j ∈ s, f j z) hi' ha, ih hs']

/-- Analytic polynomial combination near the evaluation point. -/
noncomputable def reflectedRowValue {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin (a + h + 1), ((derivativeRow c M p i).map (Int.castRingHom ℝ)).eval z *
    reflectedSolution i z

private theorem seriesAt_neg_one_int (p : ℤ[X]) :
    seriesAt (-1 : ℝ) (p.map (Int.castRingHom ℝ)) =
      map (Rat.castHom ℝ) (((p.comp (Polynomial.X - 1)).map (Int.castRingHom ℚ) : ℚ[X]) :
        PowerSeries ℚ) := by
  rw [seriesAt_apply, Polynomial.taylor_apply, Polynomial.map_comp,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, ← Polynomial.polynomial_map_coe,
    Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_map, Polynomial.C_neg, Polynomial.C_1, ← sub_eq_add_neg]
  have hm : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext
    simp
  rw [hm]

theorem coeff_analyticTaylor_reflectedRowValue {a n h : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (M p k : ℕ) :
    coeff k (analyticTaylor (-1) (reflectedRowValue (h := h) c M p)) =
      ∑ j : Fin (a + h + 1), (rationalRow (h := h) c M p j k : ℝ) * reflectedSolution j (-1) := by
  let P (i : Fin (a + h + 1)) : ℤ[X] := derivativeRow c M p i
  have hp (i : Fin (a + h + 1)) :
      AnalyticAt ℝ (fun z : ℝ ↦ ((P i).map (Int.castRingHom ℝ)).eval z) (-1) :=
    (AnalyticOnNhd.eval_polynomial ((P i).map (Int.castRingHom ℝ))) (-1) (Set.mem_univ _)
  have hy (i : Fin (a + h + 1)) := analyticAt_reflectedSolution i (by norm_num : (-1 : ℝ) < 0)
  change coeff k (analyticTaylor (-1) (fun z ↦ ∑ i : Fin (a + h + 1),
      ((P i).map (Int.castRingHom ℝ)).eval z * reflectedSolution i z)) = _
  rw [analyticTaylor_sum _ (fun i z ↦ ((P i).map (Int.castRingHom ℝ)).eval z *
    reflectedSolution i z) (fun i _ ↦ (hp i).mul (hy i))]
  simp_rw [analyticTaylor_mul (hp _) (hy _), analyticTaylor_polynomial, seriesAt_neg_one_int,
    analyticTaylor_reflectedSolution]
  simp only [mappedFundamental, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rationalRow_eq_coeff]
  change _ = (Rat.castHom ℝ) (coeff k _) * reflectedSolution j (-1)
  rw [← PowerSeries.coeff_map, mul_comm, ← coeff_C_mul]
  congr 1
  simp only [localRowProduct, map_sum, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [P, fundamentalSeries]
  ring

/-- The integer row's pairing is the scaled Taylor coefficient. -/
theorem integerRow_value {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p k : ℕ) :
    (∑ j : Fin (a + h + 1), (integerRowCoeff (h := h) c M p j k : ℝ) *
      reflectedSolution j (-1)) =
      (scaledDelta (a + h) k : ℝ) *
        coeff k (analyticTaylor (-1) (reflectedRowValue (h := h) c M p)) := by
  rw [coeff_analyticTaylor_reflectedRowValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg (fun x : ℚ ↦ (x : ℝ)) (cast_integerRowCoeff (h := h) c M p j k)
  push_cast at he
  rw [he, rationalRow, mul_assoc]

end EvenBeta
