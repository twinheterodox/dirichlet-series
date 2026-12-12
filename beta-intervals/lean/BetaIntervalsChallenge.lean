module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace PoweredBeta

noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

end PoweredBeta

namespace BetaIntervals

/-- At least one of β(6), β(8), …, β(66) is irrational. -/
theorem six_to_sixty_six :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 33 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  sorry

/-- At least one of β(8), β(10), …, β(98) is irrational. -/
theorem eight_to_ninety_eight :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ 49 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  sorry

end BetaIntervals
