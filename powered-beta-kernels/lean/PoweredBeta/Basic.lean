module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace PoweredBeta

/-- Dirichlet beta at a natural argument. -/
noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

/-- Half-indices after 2q differentiations of a kernel of pole order at most 35q. -/
def targets (q : ℕ) : Finset ℕ := Finset.Icc (q + 1) (37 * q / 2)

end PoweredBeta
