module

public import GrowingPeriod.Factors
public import GrowingPeriod.Uniform

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta hiding gain
open PeriodicDirichlet Finset Real Filter

theorem both {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (h₁ : ε < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : ℕ) [NeZero D], (D:ℝ) ≤ (s:ℝ)^(1-η) →
      ∀ u : Bool, ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (u = true → OnUnits f) →
        (1-ε)*2*sqrt (limitGain D/costFactor D u) * scaleD s D ≤ (count f δ s:ℝ) := by
  obtain ⟨T,hT⟩ := approx hε h₁
  have h : ∀ᶠ s : ℕ in atTop, ∀ P ∈ T.powerset, ∀ V ∈ T.powerset,
      ∀ (D : ℕ) [NeZero D], Range η s D →
        ∀ u : Bool, Disjoint P (primesOf D) → V ⊆ localPrimes D u →
        ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (u = true → OnUnits f) →
        constant T P V ε * window s D u ≤ (count f δ s : ℝ) := by
    apply (eventually_all_finset _).mpr
    intro P _
    apply (eventually_all_finset _).mpr
    exact fun V _ ↦ uniform hη P V _ (constant_lt h₁ hT P V)
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (ranges η)]
    with s hs hr
  intro D _ hd u δ hδ f hf hu
  exact (constant_le T D u h₁ s).trans
    (hs _ (mem_powerset.mpr sdiff_subset) _ (mem_powerset.mpr inter_subset_left)
      D (hr D hd) u (disjoint_left.mpr fun _ h hx ↦ (mem_sdiff.mp h).2 hx)
      inter_subset_right δ hδ f hf hu)

/-- Theorem 1.1. Both estimates use a single cutoff for the entire range of periods. -/
theorem irrational_count (η ε : ℝ) (hη : 0 < η) (hη₁ : η < 1)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ (D : ℕ) [NeZero D], (D:ℝ) ≤ (s:ℝ)^(1-η) →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (1-ε)*2*sqrt (K D/R D) * scaleD s D ≤ (count f δ s:ℝ) ∧
      (OnUnits f → (1-ε)*2*sqrt (K D) * scaleD s D ≤ (count f δ s:ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [both hη hε hε₁] with s hs
  intro D _ hd δ hδ f hf
  constructor
  · simpa only [cost_general,← div_div,gain_K] using hs D hd false δ hδ f hf (by simp)
  · intro hu
    simpa only [cost_units,gain_K] using hs D hd true δ hδ f hf (fun _ ↦ hu)

end GrowingPeriod
