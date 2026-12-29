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


/-- The draw at a real scale X includes exactly the integers in (X,2X]. -/
def draws (X : ℝ) := Ioc ⌊X⌋₊ ⌊2*X⌋₊

def probability (X : ℝ) (P : ℕ → Prop) : ℝ :=
  (#{n ∈ draws X | P n} : ℝ) / #(draws X)

def optimum (F : ℕ → ℕ) (r : ℕ) (X : ℝ) : ℝ :=
  ⨆ A : {A : Set ℕ // 0 ∉ A}, probability X (fits F A.val r)

def sampled (F : ℕ → ℕ) (X : ℝ) (n : ℕ) : Prop :=
  ∃ A : Set ℕ, 0 ∉ A ∧ ∀ j : ℕ, j ≤ ⌊Real.sqrt (Real.log X)⌋₊ → fits F A 2 (n+j)

theorem matching_divisor_counts :
    ∃ (F : ℕ → ℕ) (A : Set ℕ), 0 ∉ A ∧
      (¬∃ B : Set ℕ, ∀ n : ℕ, 0 < n → count B n = F n) ∧
      (∀ n : ℕ, 0 < n → ∃ B : Set ℕ, 0 ∉ B ∧ fits F B 2 n) ∧
      Tendsto (fun X ↦ probability X (fits F A 0)) atTop (𝓝 1) ∧
      Tendsto (fun X ↦ probability X (fits F A 1)) atTop (𝓝 (Real.exp (-1))) ∧
      Tendsto (fun X ↦ probability X (fits F A 2)) atTop (𝓝 0) ∧
      Tendsto (optimum F 0) atTop (𝓝 1) ∧
      Tendsto (optimum F 1) atTop (𝓝 (Real.exp (-1))) ∧
      Tendsto (optimum F 2) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ probability X (sampled F X)) atTop (𝓝 1) := by
  sorry

end Counts
