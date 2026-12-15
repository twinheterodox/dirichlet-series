module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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

def classDensity (D d : ℕ) : ℝ :=
  ∑ e ∈ (D/d).divisors, (ArithmeticFunction.moebius e : ℝ) * K (d*e)

def classCandidates (D d : ℕ) (G : Finset ℕ) : Finset ℝ :=
  (G.filter fun g ↦ D/g ∣ d).image fun g : ℕ ↦
    (g:ℝ) * ∏ p ∈ g.primeFactors \ d.primeFactors, (1 - (p:ℝ)⁻¹)

def classTerm (D d : ℕ) (G : Finset ℕ) : ℝ :=
  if h : (classCandidates D d G).Nonempty then
    classDensity D d / ((classCandidates D d G).min' h)^2
  else 0

def supportDensity (D : ℕ) (G : Finset ℕ) : ℝ :=
  ∑ d ∈ D.divisors, classTerm D d G

open Module

theorem support_count (D : ℕ) [NeZero D] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ G : Finset ℕ, G ⊆ D.divisors → G.Nonempty →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → (∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) →
      (2 * K D / sqrt (supportDensity D G) - ε) * scale s ≤ (count f δ s:ℝ) := by
  sorry

theorem simultaneous_detection (V : Submodule ℚ (ZMod D → ℚ))
    (hV : 0 < finrank ℚ V) (δ s M : ℕ) (hM : 0 < M)
    (h : ∀ f ∈ V, f ≠ 0 → M ≤ count f δ s) :
    ∃ S : Finset (Finset ℕ), S.card = (M-1) / finrank ℚ V + 1 ∧
      (∀ B ∈ S, B ⊆ (Icc 2 s).filter (fun j ↦ j % 2 = δ) ∧ B.card ≤ finrank ℚ V ∧
        ∀ f ∈ V, f ≠ 0 → ∃ j ∈ B, Irrational (L f j)) ∧
      ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C := by
  sorry

def distinctCount (f : ZMod D → ℚ) (δ s : ℕ) : ℕ := by
  classical
  exact (((Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)).image (L f)).card

theorem few_repeats (hf : f ≠ 0) (y : ℝ) (S : Finset ℕ)
    (h : ∀ j ∈ S, 2 ≤ j ∧ L f j = y) : S.card ≤ D := by
  sorry

theorem uniform_distinct (hf : f ≠ 0) (δ s : ℕ) : count f δ s ≤ D * distinctCount f δ s := by
  sorry

theorem fixed_distinct (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ δ s, count f δ s ≤ distinctCount f δ s + N := by
  sorry

end PeriodicDirichlet
