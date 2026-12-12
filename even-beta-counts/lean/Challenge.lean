module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace EvenBetaCounts

/-- The alternating Dirichlet beta series. -/
noncomputable def beta (s : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s

/-- The even beta values are counted by index through the cutoff. -/
noncomputable def irrationalCount (s : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (s / 2)).filter (fun j ↦ Irrational (beta (2 * j)))).card

/-- Number of reduced fraction classes through denominator `B`. -/
def totientSum (B : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 B, Nat.totient d

/-- The uniform even endpoint for obtaining at least `B` irrational values. -/
noncomputable def countEndpoint (B : ℕ) : ℕ :=
  2 * ⌈(totientSum B : ℝ) * (33 + (45 / 2) * Real.log B)⌉₊

noncomputable def countBound (s : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 / 135) * Real.sqrt ((s : ℝ) / Real.log s)

/-- Pairs of the desired count and the sharper cutoff in Theorem 1.2. -/
def sharperEndpoints : Finset (ℕ × ℕ) :=
  {(2, 160), (3, 364), (4, 588), (5, 1030), (6, 1296), (7, 1992),
    (8, 2502), (9, 3260), (10, 3828)}

/-- Theorem 1.1 of Hexagon 2611.00139v1. -/
theorem even_beta_irrational_count {s : ℕ} (hs : 160 ≤ s) (he : Even s) :
    ⌊countBound s⌋₊ ≤ irrationalCount s := by
  sorry

/-- The uniform family of endpoints in Theorem 1.2. -/
theorem even_beta_family_count {B : ℕ} (hB : 0 < B) :
    B ≤ irrationalCount (countEndpoint B) := by
  sorry

/-- The exact refinements listed in Theorem 1.2. -/
theorem even_beta_sharper_counts {entry : ℕ × ℕ} (h : entry ∈ sharperEndpoints) :
    entry.1 ≤ irrationalCount entry.2 := by
  sorry

/-- The unrounded bound in the large-endpoint range of Section 9. -/
theorem even_beta_unrounded_count {s : ℕ} (hs : 42170 ≤ s) (he : Even s) :
    countBound s ≤ (irrationalCount s : ℝ) := by
  sorry

end EvenBetaCounts
