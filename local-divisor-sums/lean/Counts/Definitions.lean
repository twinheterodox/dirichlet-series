module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
noncomputable section
namespace Counts
open Finset Filter Topology
open scoped Classical

/-- Number of positive divisors in the chosen set. -/
def count (A : Set ℕ) (u : ℕ) : ℕ :=
  #{d ∈ u.divisors | d ∈ A}

/-- At each depth all the previous requests are retained. -/
def fits (F : ℕ → ℕ) (A : Set ℕ) (r n : ℕ) : Prop :=
  count A n = F n ∧
  (1 ≤ r → ∀ p : ℕ, p.Prime → p ∣ n → count A (n / p) = F (n / p)) ∧
  (2 ≤ r → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p * q ∣ n →
    count A (n / (p * q)) = F (n / (p * q)))

/-- Uniform draw from the integers in (X, 2X]. -/
def chance (X : ℕ) (P : ℕ → Prop) : ℝ :=
  (#{n ∈ Ioc X (2*X) | P n} : ℝ) / X

/-- The set may depend on X but must be fixed before the sample is seen. -/
def best (F : ℕ → ℕ) (r X : ℕ) : ℝ :=
  ⨆ A : {A : Set ℕ // 0 ∉ A}, chance X (fits F A.val r)

/-- One set for the whole sampled window, chosen after seeing n. -/
def afterDraw (F : ℕ → ℕ) (X n : ℕ) : Prop :=
  ∃ A : Set ℕ, 0 ∉ A ∧ ∀ j : ℕ, j ≤ ⌊Real.sqrt (Real.log X)⌋₊ → fits F A 2 (n+j)

end Counts
