module

public import EvenBeta.ReflectedPhi
public import EvenBeta.AnalyticTaylor
public import EvenBeta.FormalLocalSystem
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The analytic solution's Taylor series is the normalized formal
solution combined with its real initial values. -/

namespace EvenBeta

open Function PowerSeries
open scoped Topology Polynomial

theorem powerSeries_eq_of_weighted_derivative {A B f g : PowerSeries ℝ}
    (hA : constantCoeff A ≠ 0) (h₀ : constantCoeff f = constantCoeff g)
    (h : A * derivative (f - g) = B * (f - g)) : f = g := by
  suffices hz : f - g = 0 by exact sub_eq_zero.mp hz
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [coeff_zero_eq_constantCoeff, map_sub, sub_eq_zero] using h₀
    | succ k =>
      let D := f - g
      have hc := congrArg (coeff k) h
      rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hc
      have hl : (∑ i ∈ Finset.range k, coeff (i + 1) A * coeff (k - (i + 1)) (derivative D)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [coeff_derivative, ih _ (by have := Finset.mem_range.mp hi; omega)]
        ring
      have hr' : (∑ i ∈ Finset.range (k + 1), coeff i B * coeff (k - i) D) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [ih _ (by omega), mul_zero]
      change (∑ i ∈ Finset.range k, coeff (i + 1) A * coeff (k - (i + 1)) (derivative D)) +
        coeff 0 A * coeff (k - 0) (derivative D) = _ at hc
      rw [hl, hr', zero_add, Nat.sub_zero, coeff_zero_eq_constantCoeff, coeff_derivative] at hc
      rcases mul_eq_zero.mp hc with ha | hh
      · exact (hA ha).elim
      · rcases mul_eq_zero.mp hh with hn | hcast
        · exact hn
        · exact (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne' hcast |>.elim

/-- The real functions in the differential system, including the constant column. -/
noncomputable def reflectedSolution : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | j + 1 => reflectedPhi (j + 1)

theorem analyticAt_reflectedSolution (j : ℕ) {z : ℝ} (hz : z < 0) :
    AnalyticAt ℝ (reflectedSolution j) z := by
  cases j with
  | zero => exact analyticAt_const
  | succ j => exact analyticAt_reflectedPhi _ hz

private theorem derivative_map_rat_real (f : PowerSeries ℚ) :
    derivative (map (Rat.castHom ℝ) f) = map (Rat.castHom ℝ) (derivative f) := by
  ext k
  simp [coeff_derivative]

noncomputable def mappedFundamental (row col : ℕ) : PowerSeries ℝ :=
  map (Rat.castHom ℝ) (fundamentalSeries row col)

private noncomputable def realExpansion {d : ℕ} (x : Fin d → ℝ) (row : ℕ) : PowerSeries ℝ :=
  ∑ j, C (x j) * mappedFundamental row j

private theorem initial_realExpansion {d : ℕ} (x : Fin d → ℝ) (row : Fin d) :
    constantCoeff (realExpansion x row) = x row := by
  have hconst (j : Fin d) : constantCoeff (mappedFundamental row j) =
      if row.val = j.val then 1 else 0 := by
    unfold mappedFundamental
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, fundamentalSeries_const]
    split <;> simp
  simp only [realExpansion, map_sum, map_mul, constantCoeff_C, hconst]
  rw [Finset.sum_eq_single row]
  · simp
  · intro j _ hj
    have hne : row.val ≠ j.val := fun he ↦ hj (Fin.ext he).symm
    simp [hne]
  · simp

private theorem derivative_mappedFundamental_zero (col : ℕ) :
    derivative (mappedFundamental 0 col) = 0 := by
  simp [mappedFundamental, derivative_map_rat_real, derivative_fundamentalSeries_zero]

private theorem derivative_mappedFundamental_one (col : ℕ) :
    (1 - C (1 / 2 : ℝ) * X) * ((1 - X) * derivative (mappedFundamental 1 col)) =
      (1 - C (1 / 2 : ℝ) * X) * C (1 / 2 : ℝ) * mappedFundamental 1 col -
        mappedFundamental 0 col := by
  have h := congrArg (map (Rat.castHom ℝ)) (derivative_fundamentalSeries_one col)
  simpa [mappedFundamental, derivative_map_rat_real] using h

private theorem derivative_mappedFundamental_succ_succ (row col : ℕ) :
    (1 - X) * derivative (mappedFundamental (row + 2) col) =
      C (1 / 2 : ℝ) * mappedFundamental (row + 2) col + mappedFundamental (row + 1) col := by
  have h := congrArg (map (Rat.castHom ℝ)) (derivative_fundamentalSeries_succ_succ row col)
  simpa [mappedFundamental, derivative_map_rat_real] using h

private theorem derivative_realExpansion_zero {d : ℕ} (x : Fin d → ℝ) :
    derivative (realExpansion x 0) = 0 := by
  simp [realExpansion, Derivation.leibniz, smul_eq_mul, derivative_mappedFundamental_zero]

private theorem derivative_realExpansion_one {d : ℕ} (x : Fin d → ℝ) :
    (1 - C (1 / 2 : ℝ) * X) * ((1 - X) * derivative (realExpansion x 1)) =
      (1 - C (1 / 2 : ℝ) * X) * C (1 / 2 : ℝ) * realExpansion x 1 -
        realExpansion x 0 := by
  simp only [realExpansion, map_sum, Derivation.leibniz, smul_eq_mul, derivative_C,
    mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = C (x j) * ((1 - C (1 / 2 : ℝ) * X) * ((1 - X) * derivative (mappedFundamental 1 j))) := by ring
    _ = _ := by rw [derivative_mappedFundamental_one]; ring

private theorem derivative_realExpansion_succ_succ {d : ℕ} (x : Fin d → ℝ) (row : ℕ) :
    (1 - X) * derivative (realExpansion x (row + 2)) =
      C (1 / 2 : ℝ) * realExpansion x (row + 2) + realExpansion x (row + 1) := by
  simp only [realExpansion, map_sum, Derivation.leibniz, smul_eq_mul, derivative_C,
    mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = C (x j) * ((1 - X) * derivative (mappedFundamental (row + 2) j)) := by ring
    _ = _ := by rw [derivative_mappedFundamental_succ_succ]; ring

private theorem analyticTaylor_neg_id : analyticTaylor (-1) (fun z ↦ -z) = 1 - X := by
  have h := analyticTaylor_polynomial (-1) (-Polynomial.X)
  simpa [seriesAt_apply, Polynomial.taylor_X, sub_eq_add_neg] using h

private theorem analyticTaylor_one_sub_half_shift :
    analyticTaylor (-1) (fun z ↦ (1 - z) / 2) = 1 - C (1 / 2 : ℝ) * X := by
  have h := analyticTaylor_polynomial (-1) (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))
  convert h using 1
  · congr 1
    funext z
    simp
    ring
  · have hc : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : PowerSeries ℝ) := by
      rw [← map_add]
      norm_num
    rw [one_div] at hc
    simp [seriesAt_apply, Polynomial.taylor_X]
    calc
      _ = C ((2 : ℝ)⁻¹) + C ((2 : ℝ)⁻¹) - C ((2 : ℝ)⁻¹) * X := by rw [hc]
      _ = _ := by ring

private theorem analyticTaylor_const' (a : ℝ) :
    analyticTaylor (-1) (fun _ ↦ a) = C a := by
  simpa [seriesAt_apply] using analyticTaylor_polynomial (-1) (Polynomial.C a)

private theorem analyticTaylor_reflectedSolution_zero :
    derivative (analyticTaylor (-1) (reflectedSolution 0)) = 0 := by
  simp [reflectedSolution, analyticTaylor_const']

private theorem analyticTaylor_reflectedSolution_one :
    (1 - C (1 / 2 : ℝ) * X) * ((1 - X) * derivative (analyticTaylor (-1) (reflectedSolution 1))) =
      (1 - C (1 / 2 : ℝ) * X) * C (1 / 2 : ℝ) * analyticTaylor (-1) (reflectedSolution 1) -
        analyticTaylor (-1) (reflectedSolution 0) := by
  have hneg : ∀ᶠ z : ℝ in 𝓝 (-1), z < 0 := Iio_mem_nhds (by norm_num)
  have h : (fun z ↦ (1 - z) / 2 * (-z * deriv (reflectedPhi 1) z)) =ᶠ[𝓝 (-1)]
      (fun z ↦ ((1 - z) / 2 * (1 / 2)) * reflectedPhi 1 z - 1) := by
    filter_upwards [hneg] with z hz
    have he := mul_deriv_reflectedPhi_one hz
    have hn : 1 - z ≠ 0 := by linarith
    field_simp [hn] at he ⊢
    linear_combination -he
  have hA : AnalyticAt ℝ (fun z : ℝ ↦ (1 - z) / 2) (-1) :=
    (analyticAt_const.sub analyticAt_id).div analyticAt_const (by norm_num)
  have hz : AnalyticAt ℝ (fun z : ℝ ↦ -z) (-1) := analyticAt_id.neg
  have hp := analyticAt_reflectedPhi 1 (by norm_num : (-1 : ℝ) < 0)
  have he := analyticTaylor_congr h
  rw [analyticTaylor_mul (f := fun z ↦ (1 - z) / 2) (g := fun z ↦ -z * deriv (reflectedPhi 1) z)
      hA (hz.mul hp.deriv), analyticTaylor_mul hz hp.deriv,
    analyticTaylor_sub (f := fun z ↦ (1 - z) / 2 * (1 / 2) * reflectedPhi 1 z)
      (g := fun _ ↦ 1) ((hA.mul analyticAt_const).mul hp) analyticAt_const,
    analyticTaylor_mul (f := fun z ↦ (1 - z) / 2 * (1 / 2)) (hA.mul analyticAt_const) hp,
    analyticTaylor_mul (g := fun _ ↦ 1 / 2) hA analyticAt_const,
    analyticTaylor_one_sub_half_shift, analyticTaylor_neg_id, analyticTaylor_deriv,
    analyticTaylor_const'] at he
  exact he

private theorem analyticTaylor_reflectedSolution_succ_succ (row : ℕ) :
    (1 - X) * derivative (analyticTaylor (-1) (reflectedSolution (row + 2))) =
      C (1 / 2 : ℝ) * analyticTaylor (-1) (reflectedSolution (row + 2)) +
        analyticTaylor (-1) (reflectedSolution (row + 1)) := by
  have hneg : ∀ᶠ z : ℝ in 𝓝 (-1), z < 0 := Iio_mem_nhds (by norm_num)
  have h : (fun z ↦ -z * deriv (reflectedPhi (row + 2)) z) =ᶠ[𝓝 (-1)]
      (fun z ↦ (1 / 2) * reflectedPhi (row + 2) z + reflectedPhi (row + 1) z) := by
    filter_upwards [hneg] with z hz
    have he := mul_deriv_reflectedPhi_succ (row + 1) hz
    linarith
  have hz : AnalyticAt ℝ (fun z : ℝ ↦ -z) (-1) := analyticAt_id.neg
  have hp := analyticAt_reflectedPhi (row + 2) (by norm_num : (-1 : ℝ) < 0)
  have hq := analyticAt_reflectedPhi (row + 1) (by norm_num : (-1 : ℝ) < 0)
  have he := analyticTaylor_congr h
  rw [analyticTaylor_mul hz hp.deriv,
    analyticTaylor_add (f := fun z ↦ (1 / 2) * reflectedPhi (row + 2) z)
      (analyticAt_const.mul hp) hq,
    analyticTaylor_mul (f := fun _ ↦ 1 / 2) analyticAt_const hp, analyticTaylor_const', analyticTaylor_neg_id,
    analyticTaylor_deriv] at he
  exact he

theorem analyticTaylor_reflectedSolution {d : ℕ} (row : Fin d) :
    analyticTaylor (-1) (reflectedSolution row) =
      ∑ col : Fin d, C (reflectedSolution col (-1)) * mappedFundamental row col := by
  let x (j : Fin d) := reflectedSolution j (-1)
  change analyticTaylor (-1) (reflectedSolution row) = realExpansion x row
  generalize hr : row.val = r at *
  induction r using Nat.strong_induction_on generalizing row with
  | ind r ih =>
    have h₀ : constantCoeff (analyticTaylor (-1) (reflectedSolution r)) =
        constantCoeff (realExpansion x r) := by
      rw [← hr, initial_realExpansion, constantCoeff_analyticTaylor]
    have prior (j : ℕ) (hj : j < r) :
        analyticTaylor (-1) (reflectedSolution j) = realExpansion x j := by
      let i : Fin d := ⟨j, by have := row.isLt; omega⟩
      exact ih j hj i rfl
    cases r with
    | zero =>
      apply powerSeries_eq_of_weighted_derivative (A := 1) (B := 0) (by simp) h₀
      simp [map_sub, analyticTaylor_reflectedSolution_zero, derivative_realExpansion_zero]
    | succ r =>
      cases r with
      | zero =>
        apply powerSeries_eq_of_weighted_derivative
          (A := (1 - C (1 / 2 : ℝ) * X) * (1 - X))
          (B := (1 - C (1 / 2 : ℝ) * X) * C (1 / 2 : ℝ)) (by simp) h₀
        have he := analyticTaylor_reflectedSolution_one
        have hf := derivative_realExpansion_one x
        rw [prior 0 (by decide)] at he
        rw [map_sub, mul_sub, mul_assoc, mul_assoc, he, hf]
        ring
      | succ r =>
        apply powerSeries_eq_of_weighted_derivative
          (A := 1 - X) (B := C (1 / 2 : ℝ)) (by simp) h₀
        have he := analyticTaylor_reflectedSolution_succ_succ r
        have hf := derivative_realExpansion_succ_succ x r
        rw [prior (r + 1) (by omega)] at he
        rw [map_sub, mul_sub, he, hf]
        ring

end EvenBeta
