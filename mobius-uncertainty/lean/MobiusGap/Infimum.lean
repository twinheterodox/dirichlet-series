module
public import MobiusGap.Density
public import MobiusGap.ProductsBound
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {ν g : AF} {T : ℕ}

theorem ratios_limit (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hd : 0 < density ν) (hg : admissible g) :
    Tendsto (ratios ν g) atTop (𝓝 (density (ν*g) * D g 1 / delta ν)) := by
  have he := (((hs _ (hν.mul hg.1)).2.1).mul (reciprocal_prod hg)).div
    (hs _ (sq_mult hν)).2.1 (delta_pos hs hν hd).ne'
  refine he.congr fun N => ?_
  simp only [Pi.div_apply,densityProd,ratios,← prod_mul_distrib,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have h := (Nat.mem_primesBelow.mp hp).2
  have hn := (sub_pos.mpr (r_lt h)).ne'
  rw [sq_mass hν h,ratio,mul_assoc,mul_div_mul_left _ _ hn,mul_comm]

theorem member (ν : AF) (T : ℕ) :
    density (ν*candidate ν T) * D (candidate ν T) 1 ∈ values ν :=
  ⟨candidate ν T,⟨candidate_mult _ _,candidate_sum _ _⟩,rfl⟩

theorem lower (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hd : 0 < density ν) (T : ℕ) : approxBest ν T * delta ν ∈ lowerBounds (values ν) := by
  rintro _ ⟨g,hg,rfl⟩
  have he : admissible g := hg
  apply (le_div_iff₀ (delta_pos hs hν hd)).mp
  exact ge_of_tendsto (ratios_limit hs hν hd he)
    ((eventually_ge_atTop (T+1)).mono fun _ hn => prod_lower hν he.1 hn)

theorem best_lower (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hd : 0 < density ν) (T : ℕ) : approxBest ν T ≤ best ν / delta ν := by
  rw [le_div_iff₀ (delta_pos hs hν hd)]
  exact le_csInf ⟨_,member ν T⟩ (lower hs hν hd T)

theorem best_upper (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hd : 0 < density ν) (ht : 0 < T) : best ν / delta ν ≤ exp (4/(T:ℝ)) * approxBest ν T := by
  have hb : BddBelow (values ν) := ⟨_,lower hs hν hd T⟩
  refine le_trans (div_le_div_of_nonneg_right (csInf_le hb (member ν T))
    (delta_pos hs hν hd).le) ?_
  have hg : admissible (candidate ν T) := ⟨candidate_mult _ _,candidate_sum _ _⟩
  exact le_of_tendsto (ratios_limit hs hν hd hg)
    ((eventually_ge_atTop (T+1)).mono fun _ hn => prod_upper hν ht hn)

theorem best_limit (hs : SannaDensity) (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    Tendsto (approxBest ν) atTop (𝓝 (best ν / delta ν)) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := best ν / delta ν)).div (continuous_exp.continuousAt.tendsto.comp (hr.const_mul 4))
    (exp_pos _).ne'
  rw [mul_zero,exp_zero,div_one] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun T => best_lower hs hν hd T)
  filter_upwards [eventually_gt_atTop 0] with T hT
  change best ν / delta ν / exp (4*r T) ≤ approxBest ν T
  rw [div_le_iff₀ (exp_pos _),r,← div_eq_mul_inv,mul_comm (approxBest _ _)]
  exact best_upper hs hν hd hT

end MobiusGap
