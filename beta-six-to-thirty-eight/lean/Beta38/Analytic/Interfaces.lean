module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Interfaces.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Analytic

open Complex Real Set MeasureTheory

def Cc : ℝ := 47 / 10

def eta : ℝ := 6

def delta : ℝ := 1 / 50

def alpha (i : Fin 34) : ℝ := (profileA i : ℝ) / 1000

def zPt (y : ℝ) : ℂ := 1 + ((eta : ℂ) + Complex.I) * (y : ℂ)

def fEnt (u : ℝ) : ℝ := u * (Real.log u - 1)

def Sconst : ℝ := (∑ i, fEnt (2 * alpha i)) - 5 * fEnt 2

def Gfun (y : ℝ) : ℝ :=
  Sconst + 5 * (∫ x in (-1 : ℝ)..1, Real.log ‖zPt y + x‖) -
    ∑ i, ∫ x in (-alpha i)..(alpha i), Real.log ‖zPt y + x‖

def potential {ι : Type} [Fintype ι] (ξ : ι → ℂ) (w : ι → ℝ) (Z : ℂ) : ℝ :=
  ∑ l, w l * (Real.log (max ‖Z - ξ l‖ delta) + Real.log (max ‖Z - (starRingEnd ℂ) (ξ l)‖ delta))

def exponent (V : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..Cc, V s) - 2 * Cc ^ 2 * Real.log (2 * Cc) + 3 * Cc ^ 2

def AnalyticCoreProp : Prop :=
  ∀ (ι : Type) [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (V : ℝ → ℝ) (Lb : ℝ),
    (∀ s l, 0 ≤ w s l) → (∀ s, ∑ l, w s l = 1) →
    ContinuousOn V (Icc 0 Cc) → (∀ s ∈ Icc 0 Cc, Lb ≤ V s) →
    (∀ s ∈ Icc 0 Cc, ∀ y : ℝ, 0 ≤ y →
      Gfun y - Real.pi * y + s * potential ξ (w s) (zPt y ^ 2) ≤ V s) →
    AnalyticProp (exponent V)

end Beta38.Analytic
