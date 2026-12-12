module

public import PeriodicDirichlet.Parameters
public import PeriodicDirichlet.Cost
public import PeriodicDirichlet.Finite
public import PeriodicDirichlet.MatchingCount

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology
variable {D δ s : ℕ} [NeZero D] {P : Primes} {u : Bool} {f : ZMod D → ℚ}

theorem budget (hP : Disjoint P (primesOf D)) (u : Bool) {X : ℝ}
    (hX : (spanD D u P:ℝ) ≤ X) :
    64 * (1 + ∑ b ∈ reduced D u P X, (b.totient:ℝ)) ≤
      (64 + 32 * (gain P * costFactor D u + factorD D u)) * X^2 := by
  have h1 : 1 ≤ X := le_trans (by exact_mod_cast
    (show 1 ≤ spanD D u P from width_pos P _)) hX
  have h0 : 0 ≤ X := by linarith
  have h := reduced_cost hP u h0
  have hm := mul_le_mul_of_nonneg_left hX (mul_nonneg h0 (factorD_pos D u).le)
  nlinarith [one_le_pow₀ h1 (n := 2)]

omit [NeZero D] in
theorem extend_count (f : ZMod D → ℚ) (δ s t : ℕ) (ht : t ≤ s+1) :
    count f δ t ≤ count f δ s + 1 := by
  classical
  unfold count
  refine (card_le_card ?_).trans (card_insert_le (s+1) _)
  intro j hj
  simp only [mem_filter,mem_Icc,mem_insert] at hj ⊢
  by_cases h : j = s+1
  · exact Or.inl h
  exact Or.inr ⟨⟨hj.1.1,by omega⟩,hj.2⟩

theorem even_extension {Q U : Finset ℕ} (F : Family Q U f) (hδ : δ ≤ 1)
    (hn : ¬Matches f δ) (h1 : 1 ≤ s) {H C : ℝ}
    (hb : 64 * (1 + ∑ b ∈ U, (b.totient:ℝ)) ≤ H) (hc : H < C)
    (hs : H+2*C+100 < s)
    (hr : log (normalizingFactor U) + 200*s + (s - H - 2*C)*log (H/C) < 0) :
    Q.card ≤ count f δ s + 2 := by
  let t := s+s%2
  have he : Even t := Nat.even_iff.mpr (by unfold t;omega)
  have ht : t ≤ s+1 := by unfold t;omega
  have hst : (s:ℝ) ≤ t := by exact_mod_cast (show s ≤ t by unfold t;omega)
  have hts : (t:ℝ) ≤ 2*s := by exact_mod_cast (show t ≤ 2*s by omega)
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hb
  have hp := hh.trans hc
  have hl := log_neg (div_pos hh hp) ((div_lt_one hp).mpr hc)
  have hh' : log (normalizingFactor U) + 100*t + (t-H-2*C)*log (H/C) < 0 := by
    linarith [mul_le_mul_of_nonpos_right hst hl.le]
  have := grid_lower F hδ hn he hb hc (hs.trans_le hst) hh'
  have := extend_count f δ s t ht
  omega

theorem nonmatching (D : ℕ) [NeZero D] (u : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, ¬Matches f δ →
      (u = true → OnUnits f) → target D u ε * scale s ≤ (count f δ s:ℝ) := by
  obtain ⟨P,a,d,hP,ha,hd,ha',h⟩ := parameters D u hε
  let b := 64 + 32 * (gain P * costFactor D u + factorD D u)
  have hb : 0 < b := by
    have := gain_pos P
    have := costFactor_pos D u
    have := factorD_pos D u
    unfold b
    positivity
  have ht := (cutoff_top ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (spanD D u P:ℝ)),
    ht.eventually (cost_eventually hP u hd),
    tendsto_natCast_atTop_atTop.eventually (scale_separation ha hb),
    tendsto_natCast_atTop_atTop.eventually (rate_negative ha hb ha' 200),
    tendsto_natCast_atTop_atTop.eventually (enough_rows D u P h)] with s h1 hm hc hs hn hl
  intro δ hδ f hf hu
  have H := even_extension (system_family hm hu) hδ hf h1 (budget hP u hm)
    hs.1 hs.2 (lt_of_le_of_lt (add_le_add_left (add_le_add_left hc _) _) hn)
  have hle : ((free D u P (cutoff a s)).card:ℝ) ≤ count f δ s + (2:ℝ) := by exact_mod_cast H
  exact le_of_add_le_add_right (hl.trans hle)

theorem uniform_lower (D : ℕ) [NeZero D] (u : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (u = true → OnUnits f) → target D u ε * scale s ≤ (count f δ s:ℝ) := by
  filter_upwards [nonmatching D u hε,matching_eventually D (target D u ε)] with s hn hm
  intro δ hδ f hf hu
  by_cases h : Matches f δ
  · exact hm δ hδ f hf h
  · exact hn δ hδ f h hu

/-- Both conclusions of Theorem 1.1, with a common threshold. -/
theorem irrational_count (D : ℕ) [NeZero D] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (2 * sqrt (K D / R D) - ε) * scale s ≤ (count f δ s:ℝ) ∧
      (OnUnits f → (2 * sqrt (K D) - ε) * scale s ≤ (count f δ s:ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [uniform_lower D false hε,uniform_lower D true hε] with s hg hu
  intro δ hδ f hf
  constructor
  · simpa only [target,cost_general,← div_div,gain_K] using
      hg δ hδ f hf (by simp)
  · intro h
    simpa only [target,cost_units,gain_K] using hu δ hδ f hf (fun _ ↦ h)

end PeriodicDirichlet
