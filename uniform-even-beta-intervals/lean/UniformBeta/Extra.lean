module

public import FifteenBeta.Multiplier
public import FifteenBeta.Glue.Main
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
noncomputable section
namespace UniformBeta
open Filter BetaIrr BetaIrr.Arith BetaIrr.Fifteen BetaIrr.Fifteen.Arith
open scoped Topology

/-- This overestimate of the extra denominator has the same exponential rate.
The two short least common multiples cover the higher powers of small primes. -/
def extra (m : ℕ) : ℕ := (nOf m).lcmUpto * (NN m).sqrt.lcmUpto ^ 2

theorem extra_pos (m : ℕ) : 0 < extra m :=
  Nat.mul_pos (Nat.lcmUpto_pos _) (pow_pos (Nat.lcmUpto_pos _) _)

theorem extra_covers (m p : ℕ) [hp : Fact p.Prime] (hle : p ≤ nOf m) :
    vge p (Nat.log p (NN m) : ℤ) (extra m : ℚ) := by
  have hp1 := hp.out.one_lt
  have hn : NN m ≠ 0 := by unfold NN; omega
  have h₁ : 1 ≤ Nat.log p (nOf m) := Nat.le_log_of_pow_le hp1 (by simpa)
  have h₂ : Nat.log p (NN m) / 2 ≤ Nat.log p (NN m).sqrt := by
    apply Nat.le_log_of_pow_le hp1
    rw [Nat.le_sqrt, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right hp.out.pos (by omega)) (Nat.pow_log_le_self p hn)
  intro _
  rw [padicValRat.of_nat, ← Nat.factorization_def _ hp.out, extra,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto _ hp.out, Nat.factorization_lcmUpto _ hp.out]
  omega

theorem extra_rate :
    Tendsto (fun m ↦ Real.log (extra m : ℝ) / (nOf m : ℝ)) atTop (𝓝 1) := by
  have hn : Tendsto nOf atTop atTop :=
    tendsto_atTop_mono (fun m ↦ show m ≤ nOf m by unfold nOf; omega) tendsto_id
  have hs : Tendsto (fun m ↦ (NN m).sqrt) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (n*n)] with m hm
    rw [Nat.le_sqrt]
    unfold NN
    omega
  have hz : Tendsto (fun m ↦ ((NN m).sqrt : ℝ) / nOf m) atTop (𝓝 0) := by
    have ht : Tendsto (fun m ↦ (7:ℝ) / (NN m).sqrt) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ ht
    filter_upwards [hs.eventually (eventually_ge_atTop 1)] with m hm
    have hm' : (0:ℝ) < (NN m).sqrt := by exact_mod_cast (show 0 < (NN m).sqrt by omega)
    rw [div_le_div_iff₀ (nOf_pos m) hm']
    exact_mod_cast (Nat.le_sqrt.mp (le_refl (NN m).sqrt)).trans
      (show NN m ≤ 7 * nOf m by unfold NN nOf; omega)
  have ha := Nat.tendsto_log_lcmUpto_div_atTop
  have h := (ha.comp hn).add (((ha.comp hs).mul hz).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with m hm
  have ht : (0:ℝ) < (NN m).sqrt := by exact_mod_cast (show 0 < (NN m).sqrt by omega)
  have h₁ := Nat.lcmUpto_pos (nOf m)
  have h₂ := Nat.lcmUpto_pos (NN m).sqrt
  simp only [Function.comp_apply, extra, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity : ((nOf m).lcmUpto : ℝ) ≠ 0) (by positivity : ((NN m).sqrt.lcmUpto : ℝ)^2 ≠ 0),
    Real.log_pow, Nat.cast_ofNat]
  rw [div_mul_div_cancel₀ ht.ne', add_div, mul_div_assoc]

end UniformBeta
