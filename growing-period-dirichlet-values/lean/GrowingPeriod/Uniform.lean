module

public import GrowingPeriod.Budget
public import GrowingPeriod.Determinant

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Real Filter
variable {η : ℝ}

theorem matching (hη : 0 < η) (t : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : ℕ) [NeZero D], Range η s D →
      ∀ u δ, δ ≤ 1 → ∀ f : ZMod D → ℚ, f ≠ 0 → Matches f δ →
      t * window s D u ≤ (count f δ s : ℝ) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (window_top hη 3),
    ht.eventually (window_top hη (8*t)),ht.eventually (eventually_ge_atTop 8),
    ht.eventually ((cutoff_sq_over 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))]
      with s h₁ h₂ h₃ h₄
  intro D _ w u δ hd f hf hm
  have hs : cutoff 1 s ^ 2 < (s:ℝ) := by
    simpa using (div_lt_iff₀ (show (0:ℝ)<s by linarith)).mp h₄
  have hh : 8*(D:ℝ) ≤ s := by
    have hv := h₁ D w false
    have hc : window s D false ^ 2 * (D:ℝ) ≤ cutoff 1 s^2 := w.small_window hη false
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg D)).trans (hc.trans hs.le)
  have hw := (w.window_pos u).le
  have hu : 8 * (t * window s D u) ≤ s := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h₂ D w u).le hw).trans ?_
    rw [← sq]
    exact (le_mul_of_one_le_right (sq_nonneg _) (factor_ge D u)).trans
      ((w.small_window hη u).trans hs.le)
  have h := matching_lower hf hm hd s
  have hb : (s:ℝ) ≤ 2 * (count f δ s:ℝ) + 2 * (D:ℝ) + 2 := by exact_mod_cast h
  linarith

/-- One threshold works for all periods with the same two finite prime sets. -/
theorem uniform (hη : 0 < η) (P V : Primes) (t : ℝ) (ht : t < 2*sqrt (gain P/drag V)) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : ℕ) [NeZero D], Range η s D →
      ∀ u : Bool, Disjoint P (primesOf D) → V ⊆ localPrimes D u →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (u = true → OnUnits f) →
      t * window s D u ≤ (count f δ s : ℝ) := by
  obtain ⟨a,d,ha,hd,h₁,h₂⟩ := choose_scale P V t ht
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb := mul_pos (coefficient_pos P V hd) (pow_pos ha 2)
  have hu := window_top hη ((width P V*gain P + width P V + 2)/(a*gain P-t))
  filter_upwards [matching hη t,hx.eventually (bounds hη ha hd P V),
    row_budget hb h₂,hx.eventually hu] with s hm hc hr he
  intro D _ w u hp hv δ hδ f hf hU
  by_cases hm' : Matches f δ
  · exact hm D w u δ hδ f hf hm'
  obtain ⟨hw,hs,hl⟩ := hc D w u hp hv
  have hh := hr D _ _ f δ (grids_family hw hU) hδ hm' hs hl
  have hi : ((grids D P V (a*window s D u)).card:ℝ) ≤ (count f δ s:ℝ)+2 := by exact_mod_cast hh
  have hj := (div_lt_iff₀ (sub_pos.mpr h₁)).mp (he D w u)
  linarith [(grids_count D P V (a*window s D u)).trans hi]

end GrowingPeriod
