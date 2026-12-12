module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace BetaCommon

open Filter Set Real
open scoped Topology

/-- Four times the derivative of the continuous profile, on the positive axis. -/
noncomputable def profileSlope (D r S x : ℝ) : ℝ :=
  4 * D * (log (x + (2*r+4)) - log x) - S * (log (x+r+4) - log (x+r))

noncomputable def profile (K D r S x : ℝ) : ℝ :=
  log K + D * ((x+(2*r+4)) * log (x+(2*r+4)) - x*log x) -
    S/4 * ((x+r+4)*log (x+r+4) - (x+r)*log (x+r)) + S*log 4

private theorem hasDerivAt_profileSlope {D r S x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (profileSlope D r S)
      (4 * ((S-D*(2*r+4))*(x^2+(2*r+4)*x) - D*(2*r+4)*r*(r+4)) /
        (x*(x+(2*r+4))*(x+r)*(x+r+4))) x := by
  have hL : 0 < x+(2*r+4) := by linarith
  have h1 : 0 < x+r := by linarith
  have h2 : 0 < x+r+4 := by linarith
  have A := (((hasDerivAt_id x).add_const (2*r+4)).log hL.ne').fun_sub
    ((hasDerivAt_id x).log hx.ne')
  have B := ((((hasDerivAt_id x).add_const r).add_const 4).log h2.ne').fun_sub
    (((hasDerivAt_id x).add_const r).log h1.ne')
  apply ((A.const_mul (4*D)).fun_sub (B.const_mul S)).congr_deriv
  change 4*D*(1/(x+(2*r+4))-1/x) - S*(1/(x+r+4)-1/(x+r)) = _
  field_simp [hx.ne', h1.ne', h2.ne', hL.ne']
  ring

private theorem hasDerivAt_profile {K D r S x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (profile K D r S) (profileSlope D r S x / 4) x := by
  have hL : 0 < x+(2*r+4) := by linarith
  have h1 : 0 < x+r := by linarith
  have h2 : 0 < x+r+4 := by linarith
  have A := (Real.hasDerivAt_mul_log hL.ne').comp x ((hasDerivAt_id x).add_const (2*r+4))
  have B := (Real.hasDerivAt_mul_log h2.ne').comp x (((hasDerivAt_id x).add_const r).add_const 4)
  have C := (Real.hasDerivAt_mul_log h1.ne').comp x ((hasDerivAt_id x).add_const r)
  have H := ((((A.fun_sub (Real.hasDerivAt_mul_log hx.ne')).const_mul D).const_add (log K)).fun_sub
    ((B.fun_sub C).const_mul (S/4))).add_const (S*log 4)
  apply H.congr_deriv
  dsimp only [profileSlope, id_eq]
  ring

private theorem slope_tendsto_top {D r S : ℝ} (hr : 0 < r) :
    Tendsto (profileSlope D r S) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ x+r) atTop atTop :=
    (tendsto_id (x := (atTop : Filter ℝ))).atTop_add tendsto_const_nhds
  have h1 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2*r+4)).const_add 1
  have h2 := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht).const_mul 4).const_add 1
  simp only [mul_zero, add_zero] at h1 h2
  have H := ((h1.log one_ne_zero).const_mul (4*D)).sub ((h2.log one_ne_zero).const_mul S)
  simp only [log_one, mul_zero, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h1p : 0 < x+r := by linarith
  have h2p : 0 < x+r+4 := by linarith
  have hLp : 0 < x+(2*r+4) := by linarith
  change 4*D*log (1+(2*r+4)*x⁻¹) - S*log (1+4*(x+r)⁻¹) = _
  rw [show 1+(2*r+4)*x⁻¹ = (x+(2*r+4))/x by field_simp,
      show 1+4*(x+r)⁻¹ = (x+r+4)/(x+r) by field_simp,
      log_div hLp.ne' hx.ne', log_div h2p.ne' h1p.ne']
  rfl

private theorem slope_tendsto_zero {D r S : ℝ} (hD : 0 < D) (hr : 0 < r) :
    Tendsto (profileSlope D r S) (𝓝[>] (0 : ℝ)) atTop := by
  let g (x : ℝ) := 4*D*log (x+(2*r+4)) - S*(log (x+r+4)-log (x+r))
  have hg : ContinuousAt g 0 := by
    dsimp only [g]
    have h0 := (continuousAt_id (x := (0 : ℝ)))
    exact ((h0.add continuousAt_const).log (by dsimp; linarith)).const_mul _ |>.sub
      ((((h0.add continuousAt_const).add continuousAt_const).log (by dsimp; linarith)).sub
        ((h0.add continuousAt_const).log (by dsimp; linarith)) |>.const_mul _)
  have H := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot
    (show 0 < 4*D by positivity))).atTop_add (hg.tendsto.mono_left nhdsWithin_le_nhds)
  apply H.congr
  intro x
  dsimp [g, profileSlope]
  ring

/-- The slope changes sign once. Its derivative has the sign of a quadratic
with one positive zero; the increasing branch approaches zero from below. -/
theorem profileSlope_sign {D r S u : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hS : D*(2*r+4) < S) (hu : 0 < u) (hs : profileSlope D r S u < 0) :
    ∃ x₀, 0 < x₀ ∧ x₀ < u ∧ profileSlope D r S x₀ = 0 ∧
      (∀ x, 0 < x → x < x₀ → 0 < profileSlope D r S x) ∧
      (∀ x, x₀ < x → profileSlope D r S x < 0) := by
  let L := 2*r+4
  let A := S-D*L
  let C := D*L*r*(r+4)
  let f := profileSlope D r S
  have hL : 0 < L := by dsimp [L]; linarith
  have hA : 0 < A := sub_pos.mpr hS
  have hC : 0 < C := by dsimp only [C]; positivity
  let q := Real.sqrt (L^2+4*C/A)
  have hqq : q^2 = L^2+4*C/A := Real.sq_sqrt (by positivity)
  have hq : L < q := by
    have hp : 0 < 4*C/A := by positivity
    have hqn : 0 ≤ q := Real.sqrt_nonneg _
    by_contra! hn
    have hh := pow_le_pow_left₀ hqn hn 2
    linarith
  let a := (q-L)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hzero : A * (a^2+L*a) = C := by
    have h := congrArg (A * ·) hqq
    dsimp only [a]
    field_simp [hA.ne'] at h
    nlinarith only [h]
  have hder (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (4 * (A*(x-a)*(x+a+L)) / (x*(x+L)*(x+r)*(x+r+4))) x := by
    apply (hasDerivAt_profileSlope (D := D) (S := S) hr hx).congr_deriv
    change 4*(A*(x^2+L*x)-C) / (x*(x+L)*(x+r)*(x+r+4)) = _
    rw [← hzero]
    congr 1
    ring
  have hcont : ContinuousOn f (Ioi 0) := fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt
  have hdec : StrictAntiOn f (Ioc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hcont.mono (fun _ hx ↦ hx.1))
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hder x hx.1).deriv]
    have hpre : A*(x-a) < 0 := mul_neg_of_pos_of_neg hA (sub_neg.mpr hx.2)
    have hplus : 0 < x+a+L := by linarith [hx.1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos hpre hplus)) (by have := hx.1; positivity)
  have hinc : StrictMonoOn f (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hcont.mono (fun _ hx ↦ ha.trans_le hx))
    intro x hx
    rw [interior_Ici] at hx
    have hx₀ := ha.trans hx
    rw [(hder x hx₀).deriv]
    exact div_pos (by have := sub_pos.mpr hx; positivity) (by positivity)
  have hneg (x : ℝ) (hx : a ≤ x) : f x < 0 := by
    have hlt := hinc hx (show x+1 ∈ Ici a from hx.trans (by linarith)) (show x < x+1 by linarith)
    have hh : f (x+1) ≤ 0 := ge_of_tendsto (slope_tendsto_top (D := D) (S := S) hr) (by
      filter_upwards [eventually_ge_atTop (x+1)] with y hy
      exact hinc.monotoneOn (show x+1 ∈ Ici a from hx.trans (by linarith)) (hx.trans (by linarith) : a ≤ y) hy)
    exact hlt.trans_le hh
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x ∧ x ∈ Ioo 0 a :=
    ((slope_tendsto_zero (S := S) hD hr).eventually_gt_atTop 0).and (Ioo_mem_nhdsGT ha)
  obtain ⟨v, hvf, hv⟩ := he.exists
  have hfa : f a < 0 := hneg a le_rfl
  have hfcont : ContinuousOn f (Icc v a) := hcont.mono (fun _ hx ↦ hv.1.trans_le hx.1)
  obtain ⟨x₀, hxa, hxz⟩ := intermediate_value_Icc' hv.2.le hfcont
    (show (0 : ℝ) ∈ Icc (f a) (f v) from ⟨hfa.le, hvf.le⟩)
  have hxp : 0 < x₀ := hv.1.trans_le hxa.1
  have hxm : x₀ ≤ a := hxa.2
  have hp (x : ℝ) (hx : 0 < x) (hxx : x < x₀) : 0 < f x := by
    rw [← hxz]
    exact hdec ⟨hx, hxx.le.trans hxm⟩ ⟨hxp, hxm⟩ hxx
  have hn (x : ℝ) (hx : x₀ < x) : f x < 0 := by
    by_cases h : a ≤ x
    · exact hneg x h
    · rw [← hxz]
      exact hdec ⟨hxp, hxm⟩ ⟨hxp.trans hx, (lt_of_not_ge h).le⟩ hx
  refine ⟨x₀, hxp, ?_, hxz, hp, hn⟩
  by_contra! hxu
  rcases lt_or_eq_of_le hxu with hl | heq
  · exact (not_lt_of_ge (hp u hu hl).le) hs
  · exact hs.ne (heq.symm ▸ hxz)

/-- The critical point supplies a global upper bound for the profile. -/
theorem profile_maximum {K D r S u : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hS : D*(2*r+4) < S) (hu : 0 < u) (hs : profileSlope D r S u < 0) :
    ∃ x₀, 0 < x₀ ∧ x₀ < u ∧ profileSlope D r S x₀ = 0 ∧
      ∀ x, 0 < x → profile K D r S x ≤ profile K D r S x₀ := by
  obtain ⟨a, ha, hau, haz, hpos, hneg⟩ := profileSlope_sign hD hr hS hu hs
  refine ⟨a, ha, hau, haz, ?_⟩
  have hc : ContinuousOn (profile K D r S) (Ioi 0) := fun x hx ↦
    (hasDerivAt_profile hr hx (K := K) (D := D) (S := S)).continuousAt.continuousWithinAt
  have hinc : MonotoneOn (profile K D r S) (Ioc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ profileSlope D r S x / 4)
      (convex_Ioc _ _) (hc.mono (fun _ hx ↦ hx.1)) ?_ ?_
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_profile hr hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact div_nonneg (hpos x hx.1 hx.2).le (by norm_num)
  have hdec : AntitoneOn (profile K D r S) (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ profileSlope D r S x / 4)
      (convex_Ici _) (hc.mono (fun _ hx ↦ ha.trans_le hx)) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_profile hr (ha.trans hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact div_nonpos_of_nonpos_of_nonneg (hneg x hx).le (by norm_num)
  intro x hx
  rcases le_total x a with h | h
  · exact hinc ⟨hx,h⟩ ⟨ha,le_rfl⟩ h
  · exact hdec le_rfl h h

noncomputable def logRatio (r x : ℝ) : ℝ := r * log (x+r) - (r+4) * log (x+r+4)

theorem logRatio_antitone {r : ℝ} (hr : 0 < r) :
    AntitoneOn (logRatio r) (Ici 0) := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (logRatio r) (-4*x / ((x+r)*(x+r+4))) x := by
    have h₁ : 0 < x+r := by linarith
    have h₂ : 0 < x+r+4 := by linarith
    have A := (((hasDerivAt_id x).add_const r).log h₁.ne').const_mul r
    have C := ((((hasDerivAt_id x).add_const r).add_const 4).log h₂.ne').const_mul (r+4)
    apply (A.fun_sub C).congr_deriv
    change r*(1/(x+r))-(r+4)*(1/(x+r+4)) = _
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ -4*x / ((x+r)*(x+r+4)))
    (convex_Ici _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd x hx.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by have := mem_Ioi.mp hx; linarith)
      (by have := mem_Ioi.mp hx; positivity)

end BetaCommon
