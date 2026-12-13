module

/- Adapted from beta-4-22-irrationality, Beta22/Statement.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import BetaIrrational.Defs

@[expose] public section

namespace Beta38

def OneOfBeta6To38 : Prop :=
  ∃ j ∈ Finset.Icc 3 19, Irrational (BetaIrr.dirichletBeta (2 * j))

example (s : ℕ) :
    BetaIrr.dirichletBeta s = ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s := rfl

example : (Finset.Icc 3 19).image (fun j : ℕ => 2 * j) =
    {6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38} := by decide

end Beta38
