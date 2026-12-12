module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace PoweredBeta

noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

end PoweredBeta

namespace UniformBeta

/-- Theorem 1.1, including the rounding of the upper endpoint. -/
theorem all_intervals (q : ℕ) (hq : 1 ≤ q) :
    ∃ s : ℕ, Even s ∧ 2*q+2 ≤ s ∧ s ≤ 2*(33*q/2) ∧ Irrational (PoweredBeta.beta s) := by
  sorry

/-- Theorem 1.2, an absolute additive constant. -/
theorem asymptotic_interval :
    ∃ C : ℝ, ∀ m : ℕ, Odd m → ∃ s : ℕ, Even s ∧ m+1 ≤ s ∧
      (s : ℝ) ≤ (299 / 20 : ℝ)*m+C ∧ Irrational (PoweredBeta.beta s) := by
  sorry

/-- Theorem 1.2, the explicit threshold and strict upper bound. -/
theorem effective_interval (m : ℕ) (hm : Odd m) (hl : 4000000001 ≤ m) :
    ∃ s : ℕ, Even s ∧ m+1 ≤ s ∧ s < 15*m ∧ Irrational (PoweredBeta.beta s) := by
  sorry

end UniformBeta
