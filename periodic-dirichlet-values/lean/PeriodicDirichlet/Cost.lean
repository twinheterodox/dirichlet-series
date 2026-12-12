module

public import PeriodicDirichlet.Constants

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {P : Primes}

theorem log_bound (hP : Disjoint P (primesOf D)) (u : Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 1 < B →
      log (normalizingFactor (reduced D u P B)) ≤
        B / 2 * (B * (gain P * costFactor D u) + factorD D u * spanD D u P) * ((1 + δ) * log B + K) := by
  obtain ⟨C,hC,hc⟩ := surcharge_bound hδ
  obtain ⟨c,hpos,ht⟩ := reduced_height D u P
  let K := C + (1 + δ) * |log c|
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun B hB ↦ ?_⟩
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  have hq : ∀ q ∈ reduced D u P B, 0 < q := fun _ h ↦ lt_trans Nat.zero_lt_one (mem_filter.mp h).2
  rw [normalizingFactor, Nat.cast_prod, log_prod]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (reduced_cost hP u hb.le)
      (show 0 ≤ (1 + δ) * log B + K by positivity))
    rw [sum_mul]
    refine sum_le_sum fun q h ↦ ?_
    rw [log_charge (hq q h)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hlog := log_le_log (show 0 < (q:ℝ) by exact_mod_cast hq q h) (ht B hb.le q h)
    rw [log_mul hpos.ne' hb.ne'] at hlog
    have hm : log q ≤ |log c| + log B := by linarith [le_abs_self (log c)]
    unfold K
    linarith [hc q (hq q h), mul_le_mul_of_nonneg_left hm hδ.le]
  · exact fun q h ↦ by exact_mod_cast (charge_pos (hq q h)).ne'

theorem cost_eventually (hP : Disjoint P (primesOf D)) (u : Bool)
    {d : ℝ} (hd : (gain P * costFactor D u) / 2 < d) :
    ∀ᶠ B : ℝ in atTop, log (normalizingFactor (reduced D u P B)) ≤ d * B^2 * log B := by
  have hr := mul_pos (gain_pos P) (costFactor_pos D u)
  let δ := (d - (gain P * costFactor D u) / 2) / (gain P * costFactor D u)
  have hδ : 0 < δ := div_pos (by linarith) hr
  have hm : (gain P * costFactor D u) / 2 * (1 + δ) < d := by
    have he : δ * (gain P * costFactor D u) = d - (gain P * costFactor D u) / 2 := div_mul_cancel₀ _ hr.ne'
    linarith
  obtain ⟨K,_,hk⟩ := log_bound hP u hδ
  have ht : Tendsto (fun B : ℝ ↦ (factorD D u * spanD D u P:ℝ) / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun B : ℝ ↦ K / log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht' := ((ht.const_add ((gain P * costFactor D u))).div_const 2).mul (hu.const_add (1+δ))
  rw [add_zero, add_zero] at ht'
  filter_upwards [eventually_gt_atTop (1:ℝ), ht'.eventually (gt_mem_nhds hm)] with B hB h
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  refine (hk B hB).trans ?_
  change ((gain P * costFactor D u) + (factorD D u * spanD D u P:ℝ) / B) / 2 * (1 + δ + K / log B) < d at h
  have hd' : 0 < d := by linarith
  field_simp at h ⊢
  linarith

end PeriodicDirichlet
