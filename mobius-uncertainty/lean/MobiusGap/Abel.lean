module
public import MobiusGap.Layers
@[expose] public section

/-! Upper estimates with the exact Gamma factor. -/
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology
namespace MobiusGap

variable {u : ℕ → ℂ} {α β U t : ℝ}

theorem Bound.abel (h : Bound u α U) (hU : 0 ≤ U) (hb : 0 < β) (hab : α + β = 1) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t →
      t^β * D u (1+t) ≤ t^β * K + U * Gamma β * (1+t) := by
  obtain ⟨K,_,hK⟩ := h.log_bound hU
  refine ⟨K,fun t ht => ?_⟩
  have hs : 0 < 1+t := by positivity
  have h₀ : IntegrableOn (fun y : ℝ => K * exp (-(1+t)*y)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul _
  have h₁ : IntegrableOn (fun y : ℝ => U * (y^(β-1) * exp (-(t*y)))) (Set.Ioi 0) := by
    apply Integrable.const_mul
    simpa [neg_mul,IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < β-1 by linarith) (show (0:ℝ) < 1 by norm_num) ht
  have ha := D_integral_bound (u := u) (show 1 < 1+t by linarith) (h₀.add h₁)
  have he : D u (1+t) ≤ (K / (1+t) + U * ((1/t)^β * Gamma β)) * (1+t) := by
    have hh := ha (fun y hy => by
      refine (mul_le_mul_of_nonneg_right (hK y hy) (exp_pos _).le).trans ?_
      rw [Pi.add_apply,add_mul,show -α = β-1 by linarith,mul_assoc _ (exp y),
        ← exp_add,show y + -(1+t)*y = -(t*y) by ring,mul_assoc])
    rw [show (fun y => ((fun z => K * exp (-(1+t)*z)) +
      (fun z => U * (z^(β-1) * exp (-(t*z))))) y) =
      (fun y => K * exp (-(1+t)*y) + U * (y^(β-1) * exp (-(t*y)))) from rfl,
      integral_add h₀ h₁, integral_const_mul,integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hs),integral_rpow_mul_exp_neg_mul_Ioi hb ht] at hh
    simpa only [mul_zero,exp_zero,neg_div_neg_eq,← mul_div_assoc,mul_one] using hh
  refine (mul_le_mul_of_nonneg_left he (rpow_pos_of_pos ht β).le).trans_eq ?_
  rw [one_div,inv_rpow ht.le]
  have htb := rpow_pos_of_pos ht β
  field_simp

theorem shrink_pow (hb : 0 < β) :
    Tendsto (fun t : ℝ => t^β) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuousAt_id (x := (0 : ℝ))).rpow_const (p := β) (Or.inr hb.le)
  simpa [zero_rpow hb.ne',id] using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

theorem Bound.major (h : Bound u α U) (hU : 0 ≤ U) (hb : 0 < β) (hab : α + β = 1) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝[>] 0) (𝓝 (U * Gamma β)) ∧
      ∀ t : ℝ, 0 < t → t^β * D u (1+t) ≤ v t := by
  obtain ⟨K,hK⟩ := h.abel hU hb hab
  refine ⟨_,?_,hK⟩
  have h₀ : Tendsto (fun t : ℝ => 1+t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simpa [Pi.add_def] using ((shrink_pow hb).mul_const K).add (h₀.const_mul (U * Gamma β))

end MobiusGap
