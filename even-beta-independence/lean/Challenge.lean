module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Linear independence of even Dirichlet beta values

The main statement is Theorem 1 of Hexagon 2611.00044v2. The span is over
the rationals in the real numbers, and its generators are the positive even
beta values through the cutoff. The span does not include an adjoined 1.
-/

namespace EvenBeta

/-- The Dirichlet beta series at a natural-number argument. -/
noncomputable def beta (s : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s

/-- The rational span of the beta values at positive even indices up to `s`. -/
noncomputable def evenBetaSpan (s : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ ((fun j : ℕ ↦ beta (2 * j)) '' Set.Icc 1 (s / 2))

/-- The dimension denoted by `D(s)` in the paper. -/
noncomputable def evenBetaDimension (s : ℕ) : ℕ :=
  Module.finrank ℚ (evenBetaSpan s)

/-- Increasing the cutoff preserves every generator of the span. -/
theorem evenBetaDimension_mono : Monotone evenBetaDimension := by
  sorry

/-- Theorem 1. The even beta values span a rational space of dimension at least
`0.21 * sqrt (s / log s)` for all sufficiently large even cutoffs. -/
theorem even_beta_independence :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (21 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) ≤
        (evenBetaDimension s : ℝ) := by
  sorry

end EvenBeta
