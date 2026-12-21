module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section

namespace AsymptoticBeta

/-- Dirichlet beta at a positive integer. -/
def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

/-- Index count through the largest allowed exponent s. -/
def irrationalCount (s : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (s / 2)).filter fun j ↦ Irrational (beta (2*j))).card

/-- The zeta series for the three integer arguments used in the constant. -/
def zeta (r : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ r

def kappa : ℝ := zeta 2 * zeta 3 / zeta 6

def scale (x : ℝ) : ℝ := Real.sqrt (x * Real.log (Real.log x) / Real.log x)

/-- Theorem 1.1 for sufficiently large even cutoffs. -/
theorem irrational_count (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤ (irrationalCount s : ℝ) := by
  sorry

open scoped Classical

theorem omit_finite (D : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤
        ((((Finset.Icc 1 (s / 2)).filter fun j ↦ Irrational (beta (2*j))) \ D).card : ℝ) := by
  sorry

theorem omit_initial (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤
        (((Finset.Icc (m+1) (s / 2)).filter fun j ↦ Irrational (beta (2*j))).card : ℝ) := by
  sorry

end AsymptoticBeta
