module
public import MobiusGap.Dilation
public import MobiusGap.Threshold
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {a : ℕ} {α β U V : ℝ}

theorem achieve (hm : MultiplicativeMean) (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hab : α+β=1) (hu : 0 < U) (huv : K a α < U * V) :
    ∃ f g, Pair f g ∧ First a g ∧ g a = 1 ∧ Bound f α U ∧ Bound g β V := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ga := Gamma_pos_of_pos hα
  have gb := Gamma_pos_of_pos hβ
  have h : 6/π^2 < U * a * Gamma β * (V * a * Gamma α) := by
    have hl := mul_lt_mul_of_pos_right huv (mul_pos ga gb)
    rw [K_mul ha hα hβ hab,wt,rpow_neg_one] at hl
    field_simp at hl ⊢
    nlinarith
  obtain ⟨Q,c,d,hd,hc,hf,hg⟩ := tuning hm hα hβ hab (by positivity) h
  refine ⟨_,_,(construction_pair Q).dilate_pair ha,dilate_first ha (input_mult Q).1,
    by simp [dilate,Nat.div_self ha,(input_mult Q).1],?_,?_⟩
  · exact ((dilate_limit ha hf).eventually
      (gt_mem_nhds ((div_lt_iff₀ ha').mpr ((div_lt_iff₀ gb).mpr hd)))).mono fun _ hx => hx.le
  · exact ((dilate_limit ha hg).eventually
      (gt_mem_nhds ((div_lt_iff₀ ha').mpr ((div_lt_iff₀ ga).mpr hc)))).mono fun _ hx => hx.le

theorem achieve_exponents (hm : MultiplicativeMean) (hα : 0 < α) (hβ : 0 < β)
    (hab : α+β ≤ 1) : ∃ f g, Pair f g ∧ First 1 g ∧ Big f α ∧ Big g β := by
  have hb : 0 < 1-α := by linarith
  have he : α + (1-α) = 1 := by ring
  have hp := K_pos (by decide : 0 < 1) hα hb he
  obtain ⟨f,g,h,hg,_,hf',hg'⟩ := achieve hm (by decide : 0 < 1) hα hb he
    one_pos (show K 1 α < 1 * (K 1 α+1) by linarith)
  have hb' : Big g (1-α) := ⟨_,by positivity,hg'⟩
  exact ⟨f,g,h,hg,⟨1,one_pos,hf'⟩,hb'.weaken (by linarith)⟩

end MobiusGap
