module

public import EvenBetaCounts.Basic

@[expose] public section

namespace EvenBetaCounts

/-- Theorem 1.1 of Hexagon 2611.00139v1. -/
theorem even_beta_irrational_count {s : ℕ} (hs : 160 ≤ s) (he : Even s) :
    ⌊countBound s⌋₊ ≤ irrationalCount s := by
  sorry

/-- The uniform family of endpoints in Theorem 1.2. -/
theorem even_beta_family_count {B : ℕ} (hB : 0 < B) :
    B ≤ irrationalCount (countEndpoint B) := by
  sorry

/-- The exact refinements listed in Theorem 1.2. -/
theorem even_beta_sharper_counts {entry : ℕ × ℕ} (h : entry ∈ sharperEndpoints) :
    entry.1 ≤ irrationalCount entry.2 := by
  sorry

/-- The unrounded bound in the large-endpoint range of Section 9. -/
theorem even_beta_unrounded_count {s : ℕ} (hs : 42170 ≤ s) (he : Even s) :
    countBound s ≤ (irrationalCount s : ℝ) := by
  sorry

end EvenBetaCounts
