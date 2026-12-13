module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Beta38

theorem interval38 :
    ∃ j ∈ Finset.Icc 3 19, Irrational
      (∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * j)) := by sorry

theorem interval54 :
    ∃ j ∈ Finset.Icc 3 27, Irrational
      (∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * j)) := by sorry

end Beta38
