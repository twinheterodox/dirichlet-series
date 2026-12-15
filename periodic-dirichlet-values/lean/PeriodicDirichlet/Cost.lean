module

public import PeriodicDirichlet.Constants

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {P : Primes}

/-- The analytic estimate only needs a linear height bound and a quadratic
totient bound. The choice of admissible denominators is independent of it. -/
structure GridBound (U : ℝ → Finset ℕ) (A E : ℝ) : Prop where
  positive : 0 < A
  large : ∀ B, 1 < B → ∀ q ∈ U B, 0 < q
  height : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 ≤ X → ∀ q ∈ U X, (q:ℝ) ≤ c * X
  total : ∀ X, 0 ≤ X → ∑ q ∈ U X, (q.totient:ℝ) ≤ X / 2 * (X * A + E)

variable {U : ℝ → Finset ℕ} {A E : ℝ}

theorem GridBound.log_bound (H : GridBound U A E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 1 < B →
      log (normalizingFactor (U B)) ≤
        B / 2 * (B * A + E) * ((1 + δ) * log B + K) := by
  obtain ⟨C,hC,hc⟩ := surcharge_bound hδ
  obtain ⟨c,hpos,ht⟩ := H.height
  let K := C + (1 + δ) * |log c|
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun B hB ↦ ?_⟩
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  have hq : ∀ q ∈ U B, 0 < q := H.large B hB
  rw [normalizingFactor, Nat.cast_prod, log_prod]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.total B hb.le)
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

theorem GridBound.cost_eventually (H : GridBound U A E)
    {d : ℝ} (hd : A / 2 < d) :
    ∀ᶠ B : ℝ in atTop, log (normalizingFactor (U B)) ≤ d * B^2 * log B := by
  have hr := H.positive
  let δ := (d - A / 2) / A
  have hδ : 0 < δ := div_pos (by linarith) hr
  have hm : A / 2 * (1 + δ) < d := by
    have he : δ * A = d - A / 2 := div_mul_cancel₀ _ hr.ne'
    linarith
  obtain ⟨K,_,hk⟩ := H.log_bound hδ
  have ht : Tendsto (fun B : ℝ ↦ E / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun B : ℝ ↦ K / log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht' := ((ht.const_add (A)).div_const 2).mul (hu.const_add (1+δ))
  rw [add_zero, add_zero] at ht'
  filter_upwards [eventually_gt_atTop (1:ℝ), ht'.eventually (gt_mem_nhds hm)] with B hB h
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  refine (hk B hB).trans ?_
  change (A + E / B) / 2 * (1 + δ + K / log B) < d at h
  have hd' : 0 < d := by linarith
  field_simp at h ⊢
  linarith

theorem reduced_bound (hP : Disjoint P (primesOf D)) (u : Bool) :
    GridBound (reduced D u P) (gain P * costFactor D u) (factorD D u * spanD D u P) where
  positive := mul_pos (gain_pos P) (costFactor_pos D u)
  large _ _ _ h := lt_trans Nat.zero_lt_one (mem_filter.mp h).2
  height := reduced_height D u P
  total _ h := reduced_cost hP u h

theorem cost_eventually (hP : Disjoint P (primesOf D)) (u : Bool)
    {d : ℝ} (hd : (gain P * costFactor D u) / 2 < d) :
    ∀ᶠ B : ℝ in atTop, log (normalizingFactor (reduced D u P B)) ≤ d * B^2 * log B :=
  (reduced_bound hP u).cost_eventually hd

end PeriodicDirichlet
