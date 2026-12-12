module

public import AsymptoticBeta.Basic

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Real Filter
open scoped Topology

def cutoff (a x : ℝ) : ℝ := a * scale x

def order (x : ℝ) : ℝ := x / log (log x)

theorem log_over_self :
    Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem ll_top : Tendsto (fun x : ℝ ↦ log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem pos_logs : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 0 < log x ∧ 0 < log (log x) :=
  (eventually_gt_atTop 0).and ((tendsto_log_atTop.eventually (eventually_gt_atTop 0)).and
    (ll_top.eventually (eventually_gt_atTop 0)))

theorem cutoff_sq {x : ℝ} (hx : 0 < x) (hl : 0 < log x) (hll : 0 < log (log x))
    (a : ℝ) :
    (cutoff a x)^2 = a^2 * (x * log (log x) / log x) := by
  rw [cutoff, mul_pow, scale, sq_sqrt (by positivity)]

theorem cutoff_sq_over (a : ℝ) :
    Tendsto (fun x ↦ cutoff a x ^ 2 / x) atTop (𝓝 0) := by
  have h := (log_over_self.comp tendsto_log_atTop).const_mul (a^2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  rw [cutoff_sq hx hl hll]
  simp only [Function.comp_apply]
  field_simp

theorem order_over :
    Tendsto (fun x ↦ order x / x) atTop (𝓝 0) := by
  refine ll_top.inv_tendsto_atTop.congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  unfold order
  simp only [Pi.inv_apply]
  field_simp

theorem log_cutoff_over {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ log (cutoff a x) / log x) atTop (𝓝 (1/2)) := by
  have h₁ : Tendsto (fun x ↦ log a / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun x ↦ log (log x) / log x) atTop (𝓝 0) :=
    log_over_self.comp tendsto_log_atTop
  have h₃ : Tendsto (fun x ↦ log (log (log x)) / log x) atTop (𝓝 0) := by
    have h := (log_over_self.comp ll_top).mul h₂
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [pos_logs] with x hx
    obtain ⟨hx,hl,hll⟩ := hx
    simp only [Function.comp_apply]
    field_simp
  have h := h₁.add (((h₃.const_add 1).sub h₂).div_const 2)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  rw [cutoff, scale, log_mul ha.ne' (by positivity), log_sqrt (by positivity),
    log_div (by positivity) hl.ne', log_mul hx.ne' hll.ne']
  field_simp

theorem cutoff_top {a : ℝ} (ha : 0 < a) :
    Tendsto (cutoff a) atTop atTop := by
  have h : Tendsto (fun x ↦ log (cutoff a x)) atTop atTop := by
    have t := (log_cutoff_over ha).pos_mul_atTop (by norm_num) tendsto_log_atTop
    refine t.congr' ?_
    filter_upwards [pos_logs] with x hx using div_mul_cancel₀ _ hx.2.1.ne'
  refine (tendsto_exp_atTop.comp h).congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  exact exp_log (show 0 < cutoff a x by unfold cutoff scale; positivity)

end AsymptoticBeta
