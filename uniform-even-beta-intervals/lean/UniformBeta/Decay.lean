module

public import UniformBeta.Arithmetic
public import UniformBeta.Rate

@[expose] public section
noncomputable section
namespace UniformBeta
open Filter BetaIrr BetaIrr.Fifteen BetaIrr.Fifteen.Size BetaIrr.Fifteen.Arith
open scoped Topology

theorem base_rate (hc : NewBound) :
    ∀ᶠ m in atTop, Real.log (D m : ℝ) + Real.log (Km m) ≤ -(252/1000)*(nOf m : ℝ) := by
  obtain ⟨e,he,har⟩ := better_arith_bound hc
  have hconst : (newCost:ℝ) + 15*Real.log 2 + (Vcert:ℝ) < -2525/10000 := by
    unfold newCost Vcert
    push_cast
    linarith [Real.log_two_lt_d9]
  filter_upwards [har, he.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num)),
    epsL_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num))] with m ha h₁ h₂
  have h : (newCost:ℝ) + 15*Real.log 2 + e m + ((Vcert:ℝ)+epsL m) ≤ -252/1000 := by
    linarith
  linarith [mul_le_mul_of_nonneg_left h (nOf_pos m).le, log_Km_le m]

theorem polynomial_rate {q : ℕ} (hq : 0 < q) :
    ∀ᶠ m in atTop, Real.log (4*(q:ℝ)*Mbd m) ≤ (1/10000)*(nOf m : ℝ) := by
  let c : ℝ := 4*q*21642/96
  have ht : Tendsto (fun m ↦ Real.log c / (nOf m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_nOf_atTop
  have hz := ht.add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_nOf_atTop)
  rw [add_zero] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num))] with m h
  have hc : 0 < c := by unfold c; positivity
  rw [show 4*(q:ℝ)*Mbd m = c * (nOf m:ℝ) by unfold Mbd c; rw [nOf_real]; ring,
      Real.log_mul hc.ne' (nOf_pos m).ne', ← div_le_iff₀ (nOf_pos m), add_div]
  exact le_of_lt h

theorem major_decay (hc : NewBound) {q r : ℕ} (hq : 0 < q) (hl : q ≤ r) (hu : 8*r ≤ 9*q) :
    Tendsto (fun m ↦ ((D m : ℝ)^q * (extra m : ℝ)^(2*r-2*q)) *
      ((4*(q:ℝ)*Mbd m)^(2*r) * Km m ^ q)) atTop (𝓝 0) := by
  have ht : Tendsto (fun m ↦ Real.exp (-(nOf m : ℝ) / 1000)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atBot_div_const (by norm_num) (tendsto_neg_atTop_atBot.comp tendsto_nOf_atTop))
  have hd (m : ℕ) : 0 < (D m : ℝ) := Rat.cast_pos.mpr (D_pos _)
  refine squeeze_zero' (Eventually.of_forall fun m ↦ ?_) ?_ ht
  · have := hd m
    have := Km_pos m
    have := Mbd_pos m
    positivity
  filter_upwards [base_rate hc,polynomial_rate hq,
    extra_rate.eventually (gt_mem_nhds (show (1:ℝ) < 1001/1000 by norm_num))] with m h₁ h₂ h₃
  have hm := Mbd_pos m
  have hk := Km_pos m
  have hD := hd m
  have he := extra_pos m
  have hs := nOf_pos m
  change Real.log (extra m:ℝ) / (nOf m:ℝ) < _ at h₃
  rw [div_lt_iff₀ hs] at h₃
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 2*q ≤ 2*r)]
  have h₄ : (8:ℝ)*r ≤ 9*q := by exact_mod_cast hu
  have h₅ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₆ : (0:ℝ) ≤ 2*r-2*q := sub_nonneg.mpr (by exact_mod_cast (show 2*q ≤ 2*r by omega))
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left h₃.le h₆, mul_le_mul_of_nonneg_right h₄ hs.le,
    mul_le_mul_of_nonneg_right h₅ hs.le,hs]

theorem decay (hc : NewBound) {q r : ℕ} (hq : 0 < q) (hl : q ≤ r) (hu : 8*r ≤ 9*q) :
    Tendsto (fun d ↦ (multiplier q r d : ℝ) * form r hq d) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall ?_)
    (major_decay hc hq hl hu)
  intro m
  have hp : 0 < (D m:ℝ) := Rat.cast_pos.mpr (D_pos m)
  simp only [Function.comp_apply, multiplier, Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast]
  rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (D m : ℝ)^q * (extra m : ℝ)^(2*r-2*q))]
  exact mul_le_mul_of_nonneg_left (form_bound m hq (by omega : 2*r < 3*q)) (by positivity)

def estimates (hc : NewBound) {q r : ℕ} (hq : 0 < q) (hl : q ≤ r) (hu : 8*r ≤ 9*q) :
    Estimates r hq where
  δ := multiplier q r
  nonzero := Eventually.of_forall fun d ↦ (multiplier_pos q r d).ne'
  constant := integral_constant hq r (by omega) hl
  coeff := integral_coeff hq r hl
  decay := decay hc hq hl hu

end UniformBeta
