module

public import AsymptoticBeta.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section
noncomputable section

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

end PeriodicDirichlet
