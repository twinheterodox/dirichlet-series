module

public import FifteenBeta.PrimeLaw
public import FifteenBeta.SeedNonzero

@[expose] public section

namespace FifteenBeta

/-- The arithmetic and decay estimates must use the same nonzero multiplier. -/
theorem of_bounds (h : Estimates (q := 1) (by decide)) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 16 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  obtain ⟨j, hj, hi⟩ := criterion (q := 1) (by decide) h (Seed.first (by decide))
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hi⟩

end FifteenBeta
