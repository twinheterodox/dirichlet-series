module

public import GrowingPeriod.FiveParameters
public import GrowingPeriod.Expense

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Finset Real Filter
open scoped Topology

namespace Selected

theorem budget5 {P : Primes} (hp : Disjoint P (primesOf 5)) (h : two ∈ P) {X : ℝ}
    (hm : (width P ∅:ℝ) ≤ X) (r : Bool) :
    64 * (1 + ((sparse r P X ((Nat.cast_nonneg _).trans hm)).T.card:ℝ)) ≤
      (64 + 32 * (gain P * 3 + 4)) * X^2 := by
  have h1 : 1 ≤ X := le_trans (by exact_mod_cast
    (show 1 ≤ width P ∅ from width_pos P _)) hm
  have hx : 0 ≤ X := by linarith
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_union_le
    (halfSet r (indices P ∅ X)) (halfSet (!r) (indices (P.erase two) {two} X)))
  rw [Nat.cast_add] at hc
  have ht := (hc.trans (add_le_add (half_weight r (index_pos hx))
    (half_weight (!r) (index_pos hx)))).trans (total_bound hp h hx)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ht 1) (by norm_num : (0:ℝ) ≤ 64)) ?_
  nlinarith [one_le_pow₀ h1 (n := 2),mul_le_mul_of_nonneg_left hm hx]

theorem five_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ δ ≤ 1, ∀ (r : Bool) (f : ZMod 5 → ℚ), f ≠ 0 →
      (∀ z, f z ≠ 0 → pair5 r z) → goal5 ε * scale s ≤ (count f δ s:ℝ) := by
  obtain ⟨P,a,d,hP,ha,hd,ha',h,h2⟩ := params hε
  let b := 64 + 32 * (gain P * 3 + 4)
  have hb : 0 < b := by have := gain_pos P;unfold b;positivity
  have ht := (cutoff_top ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (width P ∅:ℝ)),
    ht.eventually (sparse_eventually hP h2 hd),
    tendsto_natCast_atTop_atTop.eventually (scale_separation ha hb),
    tendsto_natCast_atTop_atTop.eventually (rate_negative ha hb ha' 200),
    tendsto_natCast_atTop_atTop.eventually (enough_rows 5 true P h),
    matching_eventually 5 (goal5 ε)] with s h1 hm hc hs hn hl match5
  intro δ hδ r f hf hu
  by_cases hv : Matches f δ
  · exact match5 δ hδ f hf hv
  have H := selected_even_extension (eligible h2 hm hu) hδ hv h1 (budget5 hP h2 hm r)
    hs.1 hs.2 (lt_of_le_of_lt (add_le_add_left (add_le_add_left hc _) _) hn)
  have hle : ((free 5 true P (cutoff a s)).card:ℝ) ≤ count f δ s + (2:ℝ) := by
    exact_mod_cast H
  exact le_of_add_le_add_right (hl.trans hle)

end Selected

/-- Corollary 6.1, with one threshold for both support pairs and both parities. -/
theorem sparse_five (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ δ ≤ 1, ∀ (r : Bool) (f : ZMod 5 → ℚ), f ≠ 0 →
      (∀ z, f z ≠ 0 → pair5 r z) →
      (1-ε) * 4 * sqrt (K 5 / 3) * scale s ≤ (count f δ s:ℝ) :=
  eventually_atTop.mp (Selected.five_eventually hε)

end GrowingPeriod
