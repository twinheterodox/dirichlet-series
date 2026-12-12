module

public import PeriodicDirichlet.Generator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Real MeasureTheory Set Filter
open scoped ENNReal NNReal
variable {D j : ℕ} [NeZero D]

def laplace (j n : ℕ) (t : ℝ) := t^(j-1) * exp (-(((n:ℝ)+1)*t))

theorem laplace_int (hj : 2 ≤ j) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), laplace j n t = Gamma j * (1 / ((n:ℝ)+1)^j) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (j:ℝ) by exact_mod_cast
    (show 0 < j by omega)) (show 0 < (n:ℝ)+1 by positivity)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ j)] at h
  simp only [rpow_natCast,div_pow,one_pow,Nat.cast_one] at h
  rw [mul_comm]
  exact h

theorem laplace_ok (hj : 2 ≤ j) (n : ℕ) :
    IntegrableOn (laplace j n) (Ioi 0) := by
  by_contra h
  have hv := laplace_int hj n
  rw [integral_undef h] at hv
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  exact (by positivity : 0 < Gamma j * (1 / ((n:ℝ)+1)^j)).ne hv

def summand (f : ZMod D → ℚ) (j n : ℕ) (t : ℝ) := (f (n+1):ℝ) * laplace j n t

theorem norm_sum (f : ZMod D → ℚ) (hj : 2 ≤ j) :
    Summable fun n ↦ ∫ t in Ioi (0:ℝ), ‖summand f j n t‖ := by
  obtain ⟨C,hC,hb⟩ := coeff_bound f
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hs : Summable fun n : ℕ ↦ 1 / ((n:ℝ)+1)^j := by
    simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (show 1 < j by omega))
  refine (hs.mul_left (C * Gamma j)).of_norm_bounded fun n ↦ ?_
  have he : ∫ t in Ioi (0:ℝ), ‖summand f j n t‖ =
      |(f (n+1):ℝ)| * (Gamma j * (1 / ((n:ℝ)+1)^j)) := by
    rw [← laplace_int hj n,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [summand]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ laplace j n t by have : 0 < t := ht; unfold laplace;positivity)]
  rw [he,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _) (by positivity)

theorem moment (f : ZMod D → ℚ) (hj : 2 ≤ j) :
    IntegrableOn (fun t ↦ t^(j-1) * generating f t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), t^(j-1) * generating f t = Gamma j * L f j := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := summand f j
  have hi (n) : Integrable (F n) μ := (laplace_ok hj n).const_mul _
  have hs : Summable (fun n ↦ ∫ t, ‖F n t‖ ∂μ) := norm_sum f hj
  have he (t : ℝ) (ht : 0 < t) :
      t^(j-1) * generating f t = ∑' n, F n t := by
    rw [← gen_sum f ht, ← tsum_mul_left]
    exact tsum_congr fun n ↦ mul_left_comm _ _ _
  constructor
  · have hm : AEStronglyMeasurable (fun t ↦ t^(j-1) * generating f t) μ := by
      unfold generating
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    refine ⟨hm,?_⟩
    have hd (n) : ∫⁻ t, ‖F n t‖ₑ ∂μ = ‖∫ t, ‖F n t‖ ∂μ‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi n).norm,ENNReal.coe_nnreal_eq,coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg fun t ↦ abs_nonneg (F n t))]
      simp only [coe_nnNorm, Real.norm_eq_abs]
    have hc : ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂μ < ⊤ := by
      rw [lintegral_tsum (fun n ↦ (hi n).1.eNorm),funext hd]
      exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
        (NNReal.summable_coe.1 hs.abs))
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hc
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    rw [he t ht]
    exact eNorm_tsum_le_tsum_eNorm
  · rw [setIntegral_congr_fun measurableSet_Ioi he,← integral_tsum_of_summable_integral_norm hi hs]
    have hsum := (hasSum_integral_of_summable_integral_norm hi hs).summable
    let g (n : ℕ) := (f n : ℝ) / (n:ℝ)^j
    have he' (n : ℕ) : (∫ t, F n t ∂μ) = Gamma j * g (n+1) := by
      unfold F summand μ g
      rw [integral_const_mul,laplace_int hj]
      push_cast
      ring
    simp_rw [he'] at hsum ⊢
    have h0 : Gamma j ≠ 0 := (Gamma_pos_of_pos (by exact_mod_cast (show 0 < j by omega))).ne'
    have hs' : Summable g := (summable_nat_add_iff 1).mp ((summable_mul_left_iff h0).mp hsum)
    change _ = Gamma j * ∑' i, g i
    rw [tsum_mul_left,← hs'.sum_add_tsum_nat_add 1,Finset.sum_range_one,
      show g 0 = 0 by simp [g,show j ≠ 0 by omega],zero_add]

end PeriodicDirichlet
