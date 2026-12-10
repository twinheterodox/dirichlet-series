module

public import EvenBeta.Parameters
public import EvenBeta.RationalRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-! The asymptotic comparison of the rates in the last section. The parameter
`m` parametrizes the cutoffs `a = 25 m` and `a + h = 34 m`. -/

namespace EvenBeta

open Filter
open scoped Topology

noncomputable def poleCutoff (m : ℕ) : ℝ := 25 * (m : ℝ)

noncomputable def sqrtScale (m : ℕ) : ℝ :=
  Real.sqrt (poleCutoff m * Real.log (poleCutoff m))

noncomputable def laurentCutoff (m : ℕ) : ℕ :=
  ⌊(r : ℝ) * sqrtScale m⌋₊

/-- The height rate includes the cost of using powers of the ordinary LCM
for the logarithmic equations. This adds a bounded term as the pole cutoff
increases and gives the same limiting constant as the paper. -/
noncomputable def logChi (m : ℕ) : ℝ :=
  ((omega : ℝ) * Real.log 2 + 3 * (omega : ℝ) ^ 2 +
    (omega : ℝ) ^ 2 * Real.log (poleCutoff m + 1) +
    poleCutoff m * (omega : ℝ) ^ 2 +
    (laurentCutoff m : ℝ) ^ 2 * Real.log (r : ℝ) / 2) /
      (poleCutoff m - (omega : ℝ))

noncomputable def logCoeffRate (m : ℕ) : ℝ :=
  logChi m + ((r : ℝ) + 1) * Real.log (3 / 2) +
    (kappa : ℝ) * (Real.log 8 + (harmonic (34 * m) : ℝ))

noncomputable def logValueRate (m : ℕ) : ℝ :=
  logChi m - (laurentCutoff m : ℝ) * Real.log (r : ℝ) +
    (kappa : ℝ) * (1 + Real.log 4 + (harmonic (34 * m) : ℝ))

private theorem poleCutoff_atTop : Tendsto poleCutoff atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop

private theorem log_poleCutoff_atTop :
    Tendsto (fun m ↦ Real.log (poleCutoff m)) atTop atTop :=
  Real.tendsto_log_atTop.comp poleCutoff_atTop

private theorem sqrtScale_atTop : Tendsto sqrtScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (poleCutoff_atTop.atTop_mul_atTop₀ log_poleCutoff_atTop)

private theorem eventually_poleCutoff_pos : ∀ᶠ m in atTop, 12 < poleCutoff m :=
  poleCutoff_atTop.eventually_gt_atTop _

theorem eventually_laurentCutoff_ge : ∀ᶠ m in atTop, 12 ≤ laurentCutoff m := by
  have ht := tendsto_nat_floor_atTop.comp
    (sqrtScale_atTop.const_mul_atTop (by norm_num [r] : (0 : ℝ) < (r : ℝ)))
  exact ht.eventually_ge_atTop 12

theorem rationalLogRate_le_logChi {m : ℕ} (hm : 12 < poleCutoff m) :
    rationalLogRate (25 * m) 12 (laurentCutoff m - 12) (r : ℝ) ≤ logChi m := by
  have hw : (omega : ℝ) = 12 := by norm_num [omega]
  have ha : ((25 * m : ℕ) : ℝ) = poleCutoff m := by simp [poleCutoff]
  have hs : (((laurentCutoff m - 12 : ℕ) : ℝ)) ^ 2 ≤ (laurentCutoff m : ℝ) ^ 2 := by
    gcongr
    exact_mod_cast Nat.sub_le (laurentCutoff m) 12
  have hr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by norm_num [r])
  have hl : 0 ≤ Real.log (poleCutoff m + 1) := Real.log_nonneg (by linarith)
  unfold rationalLogRate logChi
  rw [ha, hw]
  push_cast
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hm.le)
  nlinarith only [mul_le_mul_of_nonneg_right hs hr, hl]

theorem tendsto_laurentCutoff_div_sqrtScale :
    Tendsto (fun m ↦ (laurentCutoff m : ℝ) / sqrtScale m) atTop (𝓝 (r : ℝ)) := by
  have he : Tendsto (fun m ↦ (r : ℝ) - 1 / sqrtScale m) atTop (𝓝 (r : ℝ)) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (r : ℝ)) atTop (𝓝 (r : ℝ))).sub
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop
          sqrtScale_atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
  · filter_upwards [sqrtScale_atTop.eventually_gt_atTop 0] with m hm
    have hf := Nat.lt_floor_add_one ((r : ℝ) * sqrtScale m)
    apply (le_div_iff₀ hm).2
    calc
      _ = (r : ℝ) * sqrtScale m - 1 := by field_simp
      _ ≤ (laurentCutoff m : ℝ) := by unfold laurentCutoff; linarith
  · filter_upwards [sqrtScale_atTop.eventually_gt_atTop 0] with m hm
    exact (div_le_iff₀ hm).2 (Nat.floor_le (mul_nonneg (by norm_num [r]) hm.le))

private theorem tendsto_log_add_one_div_product :
    Tendsto (fun m ↦ Real.log (poleCutoff m + 1) /
      (poleCutoff m * Real.log (poleCutoff m))) atTop (𝓝 0) := by
  have hz := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop
    log_poleCutoff_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards [eventually_poleCutoff_pos] with m hm
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith)
      (Real.log_nonneg (by linarith)))
  · filter_upwards [eventually_poleCutoff_pos] with m hm
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < poleCutoff m + 1)
    have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
    calc
      _ ≤ poleCutoff m / (poleCutoff m * Real.log (poleCutoff m)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / Real.log (poleCutoff m) := by field_simp [ne_of_gt (by linarith : 0 < poleCutoff m)]

theorem tendsto_logChi_div_log :
    Tendsto (fun m ↦ logChi m / Real.log (poleCutoff m)) atTop
      (𝓝 ((r : ℝ) ^ 2 * Real.log (r : ℝ) / 2)) := by
  let c : ℝ := (omega : ℝ) * Real.log 2 + 3 * (omega : ℝ) ^ 2
  have hc := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c)).div_atTop
    (poleCutoff_atTop.atTop_mul_atTop₀ log_poleCutoff_atTop)
  have ho := tendsto_log_add_one_div_product.const_mul ((omega : ℝ) ^ 2)
  have he := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (omega : ℝ) ^ 2) atTop
    (𝓝 ((omega : ℝ) ^ 2))).div_atTop log_poleCutoff_atTop
  have hcut := ((tendsto_laurentCutoff_div_sqrtScale.pow 2).mul_const
    (Real.log (r : ℝ))).div_const 2
  have hsub := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (omega : ℝ)) atTop (𝓝 (omega : ℝ))).div_atTop
      poleCutoff_atTop)
  have ht := (((hc.add ho).add he).add hcut).div hsub (by norm_num)
  simp only [mul_zero, add_zero, zero_add, sub_zero, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_poleCutoff_pos] with m hm
  have ha : 0 < poleCutoff m := by linarith
  have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  have hx : 0 < sqrtScale m := Real.sqrt_pos.2 (mul_pos ha hl)
  have hden : poleCutoff m - (omega : ℝ) ≠ 0 := by
    norm_num [omega]
    linarith
  have hsquare : sqrtScale m ^ 2 = poleCutoff m * Real.log (poleCutoff m) :=
    Real.sq_sqrt (mul_nonneg ha.le hl.le)
  have hrhs : 1 - (omega : ℝ) / poleCutoff m ≠ 0 := by
    have he : (poleCutoff m - (omega : ℝ)) / poleCutoff m = 1 - (omega : ℝ) / poleCutoff m := by
      rw [sub_div, div_self ha.ne']
    rw [← he]
    exact div_ne_zero hden ha.ne'
  change (c / _ + (omega : ℝ) ^ 2 * _ + (omega : ℝ) ^ 2 / _ + _ ^ 2 * _ / 2) / _ = _
  rw [div_pow, hsquare]
  unfold logChi c
  field_simp [ha.ne', hl.ne', hden, hrhs]

private theorem eventually_cutoff_eq_mul :
    ∀ᶠ m : ℕ in atTop, ((34 * m : ℕ) : ℝ) = (cutoffRatio : ℝ) * poleCutoff m := by
  filter_upwards with m
  push_cast [cutoffRatio, poleCutoff]
  ring

private theorem tendsto_log_cutoff_div_log :
    Tendsto (fun m : ℕ ↦ Real.log ((34 * m : ℕ) : ℝ) / Real.log (poleCutoff m)) atTop (𝓝 1) := by
  let c := Real.log (cutoffRatio : ℝ)
  have ht : Tendsto (fun m ↦ 1 + c / Real.log (poleCutoff m)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c)).div_atTop log_poleCutoff_atTop))
  apply ht.congr'
  filter_upwards [eventually_poleCutoff_pos, eventually_cutoff_eq_mul] with m hm he
  have ha : 0 < poleCutoff m := by linarith
  have hl : Real.log (poleCutoff m) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [he, Real.log_mul (by norm_num [cutoffRatio]) ha.ne', add_div, div_self hl]
  dsimp [c]
  ring

theorem tendsto_harmonic_div_log :
    Tendsto (fun m : ℕ ↦ (harmonic (34 * m) : ℝ) / Real.log (poleCutoff m)) atTop (𝓝 1) := by
  have hcutoff : Tendsto (fun m : ℕ ↦ 34 * m) atTop atTop := by
    apply tendsto_atTop_mono (f := id) (fun m ↦ by dsimp; omega) tendsto_id
  have ht := (Real.tendsto_harmonic_sub_log.comp hcutoff).div_atTop log_poleCutoff_atTop
  have ht' := ht.add tendsto_log_cutoff_div_log
  simp only [zero_add] at ht'
  refine ht'.congr' (Eventually.of_forall ?_)
  intro m
  change ((harmonic (34 * m) : ℝ) - Real.log ((34 * m : ℕ) : ℝ)) /
    Real.log (poleCutoff m) + _ = _
  rw [sub_div]
  ring

theorem tendsto_logCoeffRate_div_log :
    Tendsto (fun m ↦ logCoeffRate m / Real.log (poleCutoff m)) atTop
      (𝓝 ((r : ℝ) ^ 2 * Real.log (r : ℝ) / 2 + (kappa : ℝ))) := by
  let fixed := ((r : ℝ) + 1) * Real.log (3 / 2) + (kappa : ℝ) * Real.log 8
  have hc := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ fixed) atTop (𝓝 fixed)).div_atTop
    log_poleCutoff_atTop
  have ht := (tendsto_logChi_div_log.add hc).add (tendsto_harmonic_div_log.const_mul (kappa : ℝ))
  simp only [add_zero, mul_one] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro m
  dsimp [fixed, logCoeffRate]
  simp only [add_div, mul_add, mul_div_assoc]
  ring

private theorem tendsto_log_div_sqrtScale :
    Tendsto (fun m ↦ Real.log (poleCutoff m) / sqrtScale m) atTop (𝓝 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp poleCutoff_atTop).sqrt
  simp only [Real.sqrt_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_poleCutoff_pos] with m hm
  have ha : 0 < poleCutoff m := by linarith
  have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  change Real.sqrt (Real.log (poleCutoff m) / poleCutoff m) = _
  rw [Real.sqrt_div hl.le, sqrtScale, Real.sqrt_mul ha.le]
  have hsa : Real.sqrt (poleCutoff m) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hsl : Real.sqrt (Real.log (poleCutoff m)) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  field_simp [hsa, hsl]
  exact Real.sq_sqrt hl.le

theorem tendsto_neg_logValueRate_div_sqrtScale :
    Tendsto (fun m ↦ -logValueRate m / sqrtScale m) atTop
      (𝓝 ((r : ℝ) * Real.log (r : ℝ))) := by
  let fixed := (kappa : ℝ) * (1 + Real.log 4)
  have hchi := tendsto_logChi_div_log.mul tendsto_log_div_sqrtScale
  have hh := (tendsto_harmonic_div_log.mul tendsto_log_div_sqrtScale).const_mul (kappa : ℝ)
  have hc := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ fixed) atTop (𝓝 fixed)).div_atTop
    sqrtScale_atTop
  have ht := ((tendsto_laurentCutoff_div_sqrtScale.mul_const (Real.log (r : ℝ))).sub hchi).sub
    (hc.add hh)
  simp only [mul_zero, add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_poleCutoff_pos] with m hm
  have ha : 0 < poleCutoff m := by linarith
  have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  have hx : 0 < sqrtScale m := Real.sqrt_pos.2 (mul_pos ha hl)
  dsimp [fixed, logValueRate]
  field_simp [hl.ne', hx.ne']
  ring

theorem rates_sign_eventually :
    ∀ᶠ m in atTop, 0 < logCoeffRate m ∧ logValueRate m < 0 := by
  have hlog : 0 < Real.log (r : ℝ) := by
    apply Real.log_pos
    norm_num [r]
  have hr : 0 < (r : ℝ) := by norm_num [r]
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  have hcoeff : 0 < (r : ℝ) ^ 2 * Real.log (r : ℝ) / 2 + (kappa : ℝ) := by positivity
  have hvalue : 0 < (r : ℝ) * Real.log (r : ℝ) := mul_pos hr hlog
  filter_upwards [tendsto_logCoeffRate_div_log.eventually_const_lt hcoeff,
    tendsto_neg_logValueRate_div_sqrtScale.eventually_const_lt hvalue,
    eventually_poleCutoff_pos, sqrtScale_atTop.eventually_gt_atTop 0] with m hc hv ha hx
  have hm : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  exact ⟨(div_pos_iff_of_pos_right hm).1 hc,
    neg_pos.mp ((div_pos_iff_of_pos_right hx).1 hv)⟩

noncomputable def progressionScale (m : ℕ) : ℝ :=
  Real.sqrt (((34 * m : ℕ) : ℝ) / Real.log ((34 * m : ℕ) : ℝ))

private noncomputable def scaleRatio (m : ℕ) : ℝ :=
  Real.sqrt ((cutoffRatio : ℝ) / (Real.log ((34 * m : ℕ) : ℝ) / Real.log (poleCutoff m)))

private theorem tendsto_scaleRatio :
    Tendsto scaleRatio atTop (𝓝 (Real.sqrt (cutoffRatio : ℝ))) := by
  have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (cutoffRatio : ℝ)) atTop
    (𝓝 (cutoffRatio : ℝ))).div tendsto_log_cutoff_div_log one_ne_zero).sqrt
  unfold scaleRatio
  simpa only [Pi.div_apply, div_one] using ht

private theorem progressionScale_eq_eventually :
    ∀ᶠ m in atTop, progressionScale m =
      (sqrtScale m / Real.log (poleCutoff m)) * scaleRatio m := by
  filter_upwards [eventually_poleCutoff_pos, eventually_cutoff_eq_mul] with m hm he
  have ha : 0 < poleCutoff m := by linarith
  have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  have hcut : (1 : ℝ) < ((34 * m : ℕ) : ℝ) := by
    rw [he]
    norm_num [cutoffRatio]
    linarith
  have hcl : 0 < Real.log ((34 * m : ℕ) : ℝ) := Real.log_pos hcut
  have hroot : sqrtScale m / Real.log (poleCutoff m) =
      Real.sqrt (poleCutoff m / Real.log (poleCutoff m)) := by
    rw [sqrtScale, Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    have hs : Real.sqrt (Real.log (poleCutoff m)) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
    field_simp [hl.ne', hs]
    rw [Real.sq_sqrt hl.le]
  rw [hroot, progressionScale, scaleRatio, ← Real.sqrt_mul (div_nonneg ha.le hl.le)]
  congr 1
  field_simp [hl.ne', hcl.ne']
  rw [he]
  ring

/-- Normalizing the ratio of the value and coefficient exponents by the
growth function in the theorem gives the limiting constant. -/
theorem tendsto_normalized_rate :
    Tendsto (fun m ↦ (-logValueRate m / logCoeffRate m) / progressionScale m)
      atTop (𝓝 limitingConstant) := by
  have hcr : 0 < (r : ℝ) ^ 2 * Real.log (r : ℝ) / 2 + (kappa : ℝ) := by
    norm_num [r, kappa]
    have hp : 0 < Real.log (39 / 10 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hsq : 0 < Real.sqrt (cutoffRatio : ℝ) := Real.sqrt_pos.2 (by norm_num [cutoffRatio])
  have ht := (tendsto_neg_logValueRate_div_sqrtScale.div
    tendsto_logCoeffRate_div_log hcr.ne').div tendsto_scaleRatio hsq.ne'
  have heq : (r : ℝ) * Real.log (r : ℝ) /
      ((r : ℝ) ^ 2 * Real.log (r : ℝ) / 2 + (kappa : ℝ)) /
      Real.sqrt (cutoffRatio : ℝ) = limitingConstant := by
    unfold limitingConstant
    field_simp [hcr.ne', hsq.ne']
  rw [heq] at ht
  apply ht.congr'
  filter_upwards [eventually_poleCutoff_pos, progressionScale_eq_eventually,
    tendsto_logCoeffRate_div_log.eventually_const_lt hcr,
    tendsto_scaleRatio.eventually_const_lt hsq] with m hm he hcoeff hratio
  have ha : 0 < poleCutoff m := by linarith
  have hl : 0 < Real.log (poleCutoff m) := Real.log_pos (by linarith)
  have hx : 0 < sqrtScale m := Real.sqrt_pos.2 (mul_pos ha hl)
  have hcb : 0 < logCoeffRate m := (div_pos_iff_of_pos_right hl).mp hcoeff
  change ((-logValueRate m / sqrtScale m) / (logCoeffRate m / Real.log (poleCutoff m))) /
    scaleRatio m = _
  rw [he]
  field_simp [hl.ne', hx.ne', hcb.ne', hratio.ne']

/-- Reduction of Theorem 1 to the dimension estimate obtained from the
linear forms at the chosen parameter values. -/
theorem lower_bound_of_rate_bound
    (h : ∀ᶠ m in atTop, -logValueRate m / logCoeffRate m ≤
      (evenBetaDimension (34 * m) : ℝ)) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (21 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) ≤
        (evenBetaDimension s : ℝ) := by
  apply lower_bound_of_multiples
  apply eventually_atTop.mp
  filter_upwards [h, tendsto_normalized_rate.eventually_const_lt limitingConstant_gt,
    eventually_cutoff_eq_mul, eventually_poleCutoff_pos] with m hm hstrict he ha
  have hcut : (1 : ℝ) < ((34 * m : ℕ) : ℝ) := by
    rw [he]
    norm_num [cutoffRatio]
    linarith
  have hp : 0 < progressionScale m := by
    exact Real.sqrt_pos.2 (div_pos (by linarith) (Real.log_pos hcut))
  exact ((lt_div_iff₀ hp).mp hstrict).le.trans hm

end EvenBeta
