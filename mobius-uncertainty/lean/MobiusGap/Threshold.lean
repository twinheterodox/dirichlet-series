module
public import MobiusGap.Necessary
@[expose] public section

/-! The two endpoint obstructions imply the entire forbidden region. -/
noncomputable section
open Filter Real
open scoped Topology
namespace MobiusGap

variable {a : ℕ} {f g : ℕ → ℂ} {α β γ : ℝ}

theorem Big.lower (h : Big f α) (hl : γ < α) : Small f γ := by
  obtain ⟨C,hC,hb⟩ := h
  have hv := ((tendsto_rpow_neg_atTop (sub_pos.mpr hl)).comp tendsto_log_atTop).const_mul C
  rw [mul_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hlog := log_pos hx
    have hp : 0 < x := by linarith
    unfold rate count
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℝ),hb] with x hx he
    have hlog := log_pos hx
    rw [Function.comp_apply]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (rpow_pos_of_pos hlog (-(α-γ))).le)
    unfold rate
    rw [div_mul_eq_mul_div,mul_assoc,← rpow_add hlog,show α + -(α-γ) = γ by ring]

theorem Big.weaken (h : Big f α) (hl : γ ≤ α) : Big f γ := by
  rcases hl.eq_or_lt with rfl|hlt
  · exact h
  exact ⟨1,one_pos,(h.lower hlt).upper 1 one_pos⟩

theorem Pair.endpoints (h : Pair f g) (ha : First a g)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    ¬ (Small f α ∧ Big g β) ∧ ¬ (Big f α ∧ Small g β) := by
  have hp := K_pos ha.1 hα hβ hab
  constructor
  · rintro ⟨hf,V,hV,hg⟩
    have hi := h.necessary ha hα hβ hab le_rfl hV.le hf.upper hg.upper
    rw [zero_mul] at hi
    exact hp.not_ge hi.le
  · rintro ⟨⟨U,hU,hf⟩,hg⟩
    have hi := h.necessary ha hα hβ hab hU.le le_rfl hf.upper hg.upper
    rw [mul_zero] at hi
    exact hp.not_ge hi.le

theorem Pair.threshold (h : Pair f g) (ha : First a g)
    (hα : 0 < α) (hβ : 0 < β) (hf : Big f α) (hg : Big g β) : α + β ≤ 1 := by
  by_contra! hl
  have hs : 0 < α + β := by linarith
  have he : α/(α+β) + β/(α+β) = 1 := by rw [← add_div,div_self hs.ne']
  exact (h.endpoints ha (div_pos hα hs) (div_pos hβ hs) he).1
    ⟨hf.lower (div_lt_self hα hl),hg.weaken (div_lt_self hβ hl).le⟩

end MobiusGap
