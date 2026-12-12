module

public import AsymptoticBeta.Scales

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Real Filter
open scoped Topology

/-- The denominator for the limiting comparison in Section 7. -/
def normalizer (x : ℝ) := x * log (log x)

theorem log_ratio_over {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x ↦ log (b * cutoff a x ^ 2 / order x) / log (log x))
      atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun x ↦ log (b * a ^ 2) / log (log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ll_top
  have hu : Tendsto (fun x ↦ log (log (log x)) / log (log x)) atTop (𝓝 0) :=
    log_over_self.comp ll_top
  have h := (ht.add (hu.const_mul 2)).sub_const 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  have hr : b * cutoff a x ^ 2 / order x = b * a^2 * (log (log x))^2 / log x := by
    rw [order, cutoff_sq hx hl hll]
    field_simp
  rw [hr, log_div (by positivity) hl.ne', log_mul (x := b * a^2) (by positivity) (by positivity), log_pow]
  push_cast
  field_simp

/-- An envelope for the logarithm of the scaled determinant.
The linear term absorbs fixed multiples of the cutoff and the order.
The parameters d and b allow slack in the two grid estimates. -/
def rate (a b d k x : ℝ) : ℝ :=
  d * cutoff a x ^ 2 * log (cutoff a x) + k * x +
  (x - b * cutoff a x ^ 2 - 2 * order x) * log (b * cutoff a x ^ 2 / order x)

theorem rate_over {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d k : ℝ) :
    Tendsto (fun x ↦ rate a b d k x / normalizer x) atTop (𝓝 (d * a ^ 2 / 2 - 1)) := by
  have hl : Tendsto (fun x ↦ k / log (log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ll_top
  have hc : Tendsto (fun x ↦ 1 - b * (cutoff a x ^ 2 / x) - 2 * (order x / x))
      atTop (𝓝 1) := by
    simpa using (((cutoff_sq_over a).const_mul b).const_sub 1).sub (order_over.const_mul 2)
  have h := (((log_cutoff_over ha).const_mul (d*a^2)).add hl).add
    (hc.mul (log_ratio_over ha hb))
  rw [show d * a ^ 2 * (1/2) + 0 + 1 * (-1) = d * a ^ 2 / 2 - 1 by ring] at h
  refine h.congr' ?_
  filter_upwards [pos_logs] with x hx
  obtain ⟨hx,hl,hll⟩ := hx
  unfold rate normalizer
  rw [cutoff_sq hx hl hll]
  field_simp

theorem rate_negative {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : d * a ^ 2 < 2) (k : ℝ) :
    ∀ᶠ x in atTop, rate a b d k x < 0 := by
  filter_upwards [pos_logs, (rate_over ha hb d k).eventually
    (gt_mem_nhds (show d * a ^ 2 / 2 - 1 < 0 by linarith))] with x hx ht
  have hpos : 0 < normalizer x := mul_pos hx.1 hx.2.2
  simpa using (div_lt_iff₀ hpos).mp ht

end AsymptoticBeta
