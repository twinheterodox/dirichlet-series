module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section

namespace AsymptoticBeta

/-- The zeta series for the three integer arguments used in the constant. -/
def zeta (r : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ r

def kappa : ℝ := zeta 2 * zeta 3 / zeta 6

def scale (x : ℝ) : ℝ := Real.sqrt (x * Real.log (Real.log x) / Real.log x)

end AsymptoticBeta

namespace PeriodicDirichlet
open Finset

variable {D : ℕ} [NeZero D]

def L (f : ZMod D → ℚ) (j : ℕ) : ℝ := ∑' n : ℕ, (f n : ℝ) / (n : ℝ) ^ j

def Matches (f : ZMod D → ℚ) (δ : ℕ) : Prop :=
  ∀ r, f (-r) = (-1 : ℚ)^δ * f r

def OnUnits (f : ZMod D → ℚ) : Prop := ∀ r, ¬IsUnit r → f r = 0

def count (f : ZMod D → ℚ) (δ s : ℕ) : ℕ := by
  classical
  exact ((Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)).card

def K (D : ℕ) : ℝ :=
  AsymptoticBeta.kappa * ∏ p ∈ D.primeFactors,
    ((p:ℝ)^2 / ((p:ℝ)^(D.factorization p) * ((p:ℝ)^2 - p + 1)))

def R (D : ℕ) : ℝ := ∏ p ∈ D.primeFactors, (1 + (p:ℝ)⁻¹)

end PeriodicDirichlet

namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Real
def scaleD (x : ℝ) (D : ℕ) := sqrt (x * log (log x) / log (x*D))
def pair5 (r : Bool) (z : ZMod 5) : Prop :=
  if r then z = 1 ∨ z = -1 else z = 2 ∨ z = -2

theorem irrational_count (η ε : ℝ) (hη : 0 < η) (hη₁ : η < 1)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ (D : ℕ) [NeZero D], (D:ℝ) ≤ (s:ℝ)^(1-η) →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (1-ε)*2*sqrt (K D/R D) * scaleD s D ≤ (count f δ s:ℝ) ∧
      (OnUnits f → (1-ε)*2*sqrt (K D) * scaleD s D ≤ (count f δ s:ℝ)) := by
  sorry

theorem universal_count (η ε : ℝ) (hη : 0 < η) (hη₁ : η < 1)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ (D : ℕ) [NeZero D], (D:ℝ) ≤ (s:ℝ)^(1-η) →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
        (1-ε)*π*sqrt (2/3) * sqrt ((s:ℝ)*log (log s)/(D*log ((s:ℝ)*D))) ≤
          (count f δ s:ℝ) := by
  sorry

theorem sparse_five (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ δ ≤ 1, ∀ (r : Bool) (f : ZMod 5 → ℚ), f ≠ 0 →
      (∀ z, f z ≠ 0 → pair5 r z) →
      (1-ε) * 4 * sqrt (K 5 / 3) * scale s ≤ (count f δ s:ℝ) := by
  sorry

end GrowingPeriod
