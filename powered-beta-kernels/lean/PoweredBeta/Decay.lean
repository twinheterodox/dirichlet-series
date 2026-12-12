module

public import PoweredBeta.Size
public import PoweredBeta.PrimeLaw
public import PoweredBeta.Bound.Arith

@[expose] public section
noncomputable section
namespace PoweredBeta
open Filter BetaIrr BetaIrr.I3 BetaIrr.I3.Size BetaIrr.I3.Arith
open scoped Topology

/-- The factorials cancel in the sum of the two logarithmic estimates. -/
theorem decay_base (hc : IntegralBound) :
    Tendsto (fun m ↦ (D m:ℝ) * Km m) atTop (𝓝 0) := by
  obtain ⟨e,he,har⟩ := arith_bound hc
  have hconst : (intervalCost:ℝ) + 20*Real.log 2 + (Vcert:ℝ) < -6/1000 := by
    unfold intervalCost Vcert; push_cast
    linarith [Real.log_two_lt_d9]
  have ht : Tendsto (fun m : ℕ ↦ Real.exp (-(m:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hd (m : ℕ) : 0 < (D m : ℝ) := Rat.cast_pos.mpr (D_pos _)
  refine squeeze_zero' (Eventually.of_forall fun m ↦ mul_nonneg (hd m).le (Km_pos m).le) ?_ ht
  filter_upwards [har, he.eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num)),
    epsL_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num))] with m ha h1 h2
  rw [← Real.log_le_iff_le_exp (mul_pos (hd m) (Km_pos m)), Real.log_mul (hd m).ne' (Km_pos m).ne']
  have ht' : (intervalCost:ℝ) + 20*Real.log 2 + e m + ((Vcert:ℝ)+epsL m) ≤ -4/1000 := by
    linarith
  have hl := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) (nOf m))
  have hn := nOf_real m
  linarith [log_Km_le m, Nat.cast_nonneg (α := ℝ) m]

theorem decay (hc : IntegralBound) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun d ↦ (multiplier q d : ℝ) * form hq d) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht : Tendsto (fun m ↦ ((4*(q:ℝ))^2 * ((D m:ℝ) * Km m))^q) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow hq.ne'] using
      ((decay_base hc).const_mul ((4*(q:ℝ))^2)).pow q
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall ?_) ht
  intro m
  have hp : 0 < (D m:ℝ) := Rat.cast_pos.mpr (D_pos m)
  simp only [Function.comp_apply, multiplier, Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_pow]
  rw [mul_assoc, abs_mul, abs_of_pos (pow_pos hp q), mul_left_comm _ (D m:ℝ) (Km m),
    mul_pow (D m:ℝ)]
  exact mul_le_mul_of_nonneg_left (form_bound m hq) (pow_nonneg hp.le _)

def estimates (hc : IntegralBound) {q : ℕ} (hq : 0 < q) :
    Estimates hq where
  δ := multiplier q
  nonzero := Eventually.of_forall fun d ↦ (multiplier_pos q d).ne'
  constant := integral_constant hq
  coeff := integral_coeff hq
  decay := decay hc hq

theorem from_certificates (hc : IntegralBound)
    {q : ℕ} (hq : 0 < q) (hs : seed hq ≠ 0) :
    ∃ j ∈ targets q, Irrational (beta (2*j)) := criterion hq (estimates hc hq) hs

end PoweredBeta
