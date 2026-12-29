module
public import Counts.Definitions
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

/-- The draw at a real scale X includes exactly the integers in (X,2X]. -/
def draws (X : ℝ) := Ioc ⌊X⌋₊ ⌊2*X⌋₊

def probability (X : ℝ) (P : ℕ → Prop) : ℝ :=
  (#{n ∈ draws X | P n} : ℝ) / #(draws X)

def optimum (F : ℕ → ℕ) (r : ℕ) (X : ℝ) : ℝ :=
  ⨆ A : {A : Set ℕ // 0 ∉ A}, probability X (fits F A.val r)

def sampled (F : ℕ → ℕ) (X : ℝ) (n : ℕ) : Prop :=
  ∃ A : Set ℕ, 0 ∉ A ∧ ∀ j : ℕ, j ≤ ⌊Real.sqrt (Real.log X)⌋₊ → fits F A 2 (n+j)

end Counts
