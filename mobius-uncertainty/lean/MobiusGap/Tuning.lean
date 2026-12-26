module
public import MobiusGap.Crossing
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {α β u v : ℝ}

theorem tuning (hm : MultiplicativeMean) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1)
    (hu : 0 < u) (huv : 6/π^2 < u*v) :
    ∃ (Q : Classifier) (c d : ℝ), d < u ∧ c < v ∧
      Tendsto (rate (output Q) α) atTop (𝓝 (d / Gamma β)) ∧
      Tendsto (rate (input Q) β) atTop (𝓝 (c / Gamma α)) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := (hr.const_add 1).mul square_lim
  rw [add_zero,one_mul] at hs
  obtain ⟨Y,hy,hy'⟩ := ((eventually_gt_atTop 0).and (hs.eventually (gt_mem_nhds huv))).exists
  have ha : α < 1 := by linarith
  have hb : β < 1 := by linarith
  have hp := split_balanced hα ha
  obtain ⟨b,hb',h,_⟩ := hm _ _ (input_mult _) hα ha (hp.congr fun _ he => flag_input he _)
  obtain ⟨Q,c,hQ,hY,hc,hlo,hhi⟩ := tune hα hβ hab hb' h hp hy (div_pos (square_pos Y) hu)
  obtain ⟨c',_,hc',hg⟩ := hm _ _ (input_mult _) hα ha (hQ.congr fun _ he => flag_input he _)
  have he := tendsto_nhds_unique hc' hc
  subst c'
  have hq := hQ.compl
  rw [show 1-α = β by linarith] at hq hg
  obtain ⟨d,_,hd,hf⟩ := hm _ _ (output_mult _) hβ hb (hq.congr fun _ he => flag_output he _)
  rw [show 1-β = α by linarith] at hf
  have le : c*d ≤ square Y := le_of_tendsto (hc.mul hd)
    ((eventually_ge_atTop Y).mono fun _ hN => product_ceiling hab hN hY)
  refine ⟨Q,c,d,?_,hhi.trans_lt ?_,hf,hg⟩
  · exact lt_of_mul_lt_mul_left (le.trans_lt ((div_lt_iff₀ hu).mp hlo))
      (div_pos (square_pos Y) hu |>.trans hlo).le
  rw [← mul_div_assoc,div_lt_iff₀ hu,mul_comm v]
  exact hy'

end MobiusGap
