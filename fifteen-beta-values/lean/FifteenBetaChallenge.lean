module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace PoweredBeta

noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

end PoweredBeta

namespace FifteenBeta

/-- At least one of β(4), β(6), …, β(32) is irrational. -/
theorem four_to_thirty_two :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 16 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  sorry

end FifteenBeta
