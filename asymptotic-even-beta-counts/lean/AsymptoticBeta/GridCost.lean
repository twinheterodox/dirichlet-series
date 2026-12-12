module

public import AsymptoticBeta.Expense

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real Filter
open scoped Topology

theorem density_pos (P : Finset Nat.Primes) : 0 < density P := by
  refine div_pos (prod_pos fun p _ ↦ ?_) (by norm_num)
  have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  unfold densityFactor
  positivity

theorem log_expense_bound {P : Finset Nat.Primes} (hP : two ∉ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 1 < B →
      log (normalizingFactor (grids P B)) ≤
        B / 2 * (B * density P + period P) * ((1 + δ) * log B + K) := by
  obtain ⟨C,hC,hc⟩ := surcharge_bound hδ
  obtain ⟨c,hpos,ht⟩ := grid_height P
  let K := C + (1 + δ) * |log c|
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun B hB ↦ ?_⟩
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  have hq : ∀ q ∈ grids P B, 0 < q := fun _ h ↦ (grids_bound hP hb.le h).1
  rw [normalizingFactor, Nat.cast_prod, log_prod]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (grids_totient hP hb.le)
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

theorem grid_cost {P : Finset Nat.Primes} (hP : two ∉ P)
    {d : ℝ} (hd : density P / 2 < d) :
    ∀ᶠ B : ℝ in atTop, log (normalizingFactor (grids P B)) ≤ d * B^2 * log B := by
  have hr := density_pos P
  let δ := (d - density P / 2) / density P
  have hδ : 0 < δ := div_pos (by linarith) hr
  have hm : density P / 2 * (1 + δ) < d := by
    have he : δ * density P = d - density P / 2 := div_mul_cancel₀ _ hr.ne'
    linarith
  obtain ⟨K,_,hk⟩ := log_expense_bound hP hδ
  have ht : Tendsto (fun B : ℝ ↦ (period P:ℝ) / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun B : ℝ ↦ K / log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht' := ((ht.const_add (density P)).div_const 2).mul (hu.const_add (1+δ))
  rw [add_zero, add_zero] at ht'
  filter_upwards [eventually_gt_atTop (1:ℝ), ht'.eventually (gt_mem_nhds hm)] with B hB h
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  refine (hk B hB).trans ?_
  change (density P + (period P:ℝ) / B) / 2 * (1 + δ + K / log B) < d at h
  have hd' : 0 < d := by linarith
  field_simp at h ⊢
  linarith

end AsymptoticBeta
