module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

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

def exponents (f : ZMod D → ℚ) (δ : ℕ) :=
  {j : ℕ // 2 ≤ j ∧ j % 2 = δ ∧ L f j ≠ 0}

open AsymptoticBeta Real

abbrev Qbar := algebraicClosure ℚ ℂ

theorem irrational_count (D : ℕ) [NeZero D] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
      (2 * sqrt (K D / R D) - ε) * scale s ≤ (count f δ s:ℝ) ∧
      (OnUnits f → (2 * sqrt (K D) - ε) * scale s ≤ (count f δ s:ℝ)) := by
  sorry

variable {f : ZMod D → ℚ} {δ : ℕ}

theorem few_zeros (hf : f ≠ 0) (S : Finset ℕ)
    (h : ∀ j ∈ S, 2 ≤ j ∧ L f j = 0) : S.card < D := by
  sorry

theorem independent (hf : Matches f δ) :
    LinearIndependent Qbar (fun j : exponents f δ ↦ (L f j.val : ℂ)) := by
  sorry

end PeriodicDirichlet
