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

theorem irrationalCount_mono : Monotone irrationalCount := by
  classical
  intro a b hab
  unfold irrationalCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  exact ⟨⟨hj.1.1, hj.1.2.trans (Nat.div_le_div_right hab)⟩, hj.2⟩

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

end EvenBetaCounts
