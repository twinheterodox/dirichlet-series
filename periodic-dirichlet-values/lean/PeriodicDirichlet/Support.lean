module

public import PeriodicDirichlet.Cutoffs
public import PeriodicDirichlet.Finish

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology

namespace Support
variable {D : ℕ} [NeZero D] {P : Primes} {G : Finset ℕ}

theorem bound (hP : Disjoint P (primesOf D)) (hG : G ⊆ D.divisors) (hne : G.Nonempty) :
    GridBound (grid D G P) (gain P * supportCost D G) (margin D G P) where
  positive := mul_pos (gain_pos P) (cost_pos hG hne)
  large _ _ _ h := lt_trans Nat.zero_lt_one (mem_filter.mp h).2
  height := grid_height D G P
  total _ h := grid_cost hP G h

theorem budget (hP : Disjoint P (primesOf D)) {X : ℝ}
    (hm : margin D G P ≤ X) (h1 : 1 ≤ X) :
    64 * (1 + ∑ b ∈ grid D G P X, (b.totient:ℝ)) ≤
      (64 + 32 * (gain P * supportCost D G + 1)) * X^2 := by
  have h0 : 0 ≤ X := by linarith
  have h := grid_cost hP G h0
  nlinarith [one_le_pow₀ h1 (n := 2),mul_le_mul_of_nonneg_left hm h0]

theorem lower (hG : G ⊆ D.divisors) (hne : G.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) →
      (2 * sqrt (limitGain D / supportCost D G) - ε) * scale s ≤ (count f δ s:ℝ) := by
  obtain ⟨P,a,d,hP,ha,hd,ha',h⟩ := choose_parameters D (cost_pos hG hne) hε
  let b := 64 + 32 * (gain P * supportCost D G + 1)
  have hb : 0 < b := by
    have := gain_pos P
    have := cost_pos hG hne
    unfold b
    positivity
  have ht := (cutoff_top ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (spanD D false P + reserve D G P)),
    ht.eventually (eventually_ge_atTop (margin D G P)),
    ht.eventually ((bound hP hG hne).cost_eventually hd),
    tendsto_natCast_atTop_atTop.eventually (scale_separation ha hb),
    tendsto_natCast_atTop_atTop.eventually (rate_negative ha hb ha' 200),
    tendsto_natCast_atTop_atTop.eventually (enough_rows_after D false P (reserve D G P) h),
    matching_eventually D (2 * sqrt (limitGain D / supportCost D G) - ε)]
      with s h1 hx hr hm hc hs hn hl hmatch
  intro δ hδ f hf hu
  by_cases hpar : Matches f δ
  · exact hmatch δ hδ f hf hpar
  have H := even_extension (system hP hG (le_sub_iff_add_le.mpr hr) hu) hδ hpar h1
    (budget hP hm hx) hs.1 hs.2 (lt_of_le_of_lt (add_le_add_left (add_le_add_left hc _) _) hn)
  have hle : ((free D false P (cutoff a s - reserve D G P)).card:ℝ) ≤ count f δ s + (2:ℝ) :=
    by exact_mod_cast H
  exact le_of_add_le_add_right (hl.trans hle)

end Support

/-- The support refinement, with a single threshold for all profiles and both parities. -/
theorem factored_count (D : ℕ) [NeZero D] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ G : Finset ℕ, G ⊆ D.divisors → G.Nonempty →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) →
      (2 * sqrt (K D * D.totient / supportCost D G) - ε) * scale s ≤ (count f δ s:ℝ) := by
  have hg : K D * D.totient = limitGain D := by
    rw [← gain_K,div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos D)).ne')]
  rw [hg]
  have hall : ∀ᶠ s : ℕ in atTop, ∀ G ∈ D.divisors.powerset.filter Finset.Nonempty,
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) →
      (2 * sqrt (limitGain D / supportCost D G) - ε) * scale s ≤ (count f δ s:ℝ) := by
    rw [eventually_all_finset]
    intro G hG
    obtain ⟨hs,hne⟩ := mem_filter.mp hG
    exact Support.lower (mem_powerset.mp hs) hne hε
  apply eventually_atTop.mp
  filter_upwards [hall] with s hs
  exact fun G hG hne ↦ hs G (mem_filter.mpr ⟨mem_powerset.mpr hG,hne⟩)

/-- The prescribed-support corollary in the notation of the paper. -/
theorem support_count (D : ℕ) [NeZero D] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ G : Finset ℕ, G ⊆ D.divisors → G.Nonempty →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) →
      (2 * K D / sqrt (supportDensity D G) - ε) * scale s ≤ (count f δ s:ℝ) := by
  obtain ⟨N,hN⟩ := factored_count D ε hε
  refine ⟨N,fun s hs G hG hne ↦ ?_⟩
  rw [Support.coefficient hG hne]
  exact hN s hs G hG hne

end PeriodicDirichlet
