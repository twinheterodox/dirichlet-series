module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public noncomputable section
namespace Ordinary
open Complex Real Filter Finset

def beta (k : ℕ) : ℝ := ∑' n : ℕ, (-1 : ℝ)^n / (2*(n:ℝ)+1)^k

def zeta (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^k

/-- The entries in the order π, log 2, β(2), ζ(3), ... . -/
def entry : ℕ → ℝ
  | 0 => Real.pi
  | 1 => Real.log 2
  | n+2 => if Even (n+2) then beta (n+2) else zeta (n+2)

def tau : ℂ := 2 * (Real.pi : ℂ) * I

def turn (m : ℕ) : ℂ := tau * (m - (1:ℂ)/4)

/-- A smooth representative of the winding class. Its interior is in the open unit disk. -/
def liftPath (m : ℕ) (t : ℝ) : ℂ := (t : ℂ) * (t - 1 + turn m)

def path (m : ℕ) (t : ℝ) : ℂ := -Complex.exp (liftPath m t)

/-- The letter true denotes a = dz/z, and false denotes b = dz/(1-z). -/
def form (z : ℝ → ℂ) (a : Bool) (t : ℝ) : ℂ :=
  (if a then z t else 1 - z t)⁻¹ * deriv z t

def integral (z : ℝ → ℂ) : List Bool → ℝ → ℂ
  | [], _ => 1
  | a :: l, t => ∫ s in (0 : ℝ)..t, form z a s * integral z l s

/-- Index n represents polylogarithm order n+1. -/
def polylog : ℕ → ℂ → ℂ
  | 0, z => -Complex.log (1-z)
  | n+1, z => ∑' j : ℕ, z^j / (j : ℂ)^(n+2)

def difference (n : ℕ) := polylog n I - polylog n (-1)

def weight (n m : ℕ) : ℚ :=
  (Lagrange.basis (range (n+1)) (fun j : ℕ => (j:ℚ)) m).eval (1/4)

def average (n : ℕ) (l : List Bool) : ℂ :=
  ∑ m ∈ range (n+1), (weight n m : ℂ) * integral (path m) l 1

end Ordinary
