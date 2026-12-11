module

public import EvenBetaCounts

@[expose] public section

namespace EvenBetaCounts

/-- Theorem 1.1 of Hexagon 2611.00139v1. -/
theorem even_beta_irrational_count {s : ℕ} (hs : 160 ≤ s) (he : Even s) :
    ⌊countBound s⌋₊ ≤ irrationalCount s :=
  rounded_of_formsConstruction formsConstruction hs he

/-- The uniform family of endpoints in Theorem 1.2. -/
theorem even_beta_family_count {B : ℕ} (hB : 0 < B) :
    B ≤ irrationalCount (countEndpoint B) :=
  family_of_formsConstruction formsConstruction hB

/-- The exact refinements listed in Theorem 1.2. -/
theorem even_beta_sharper_counts {entry : ℕ × ℕ} (h : entry ∈ sharperEndpoints) :
    entry.1 ≤ irrationalCount entry.2 :=
  sharper_of_formsConstruction formsConstruction h

/-- The unrounded bound in the large-endpoint range of Section 9. -/
theorem even_beta_unrounded_count {s : ℕ} (hs : 42170 ≤ s) (he : Even s) :
    countBound s ≤ (irrationalCount s : ℝ) :=
  unrounded_of_formsConstruction formsConstruction hs he

end EvenBetaCounts
