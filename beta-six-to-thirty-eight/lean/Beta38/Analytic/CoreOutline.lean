module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/CoreOutline.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial MeasureTheory Set Filter Topology

def Mr (n : ℕ) : ℝ := 1000 * (n : ℝ)

def gam (n : ℕ) (y : ℝ) : ℂ := (Mr n : ℂ) * zPt y + 1 / 2

def wC (n : ℕ) (z : ℂ) : ℂ :=
  (normConst n : ℂ) * ((numPoly n : ℂ[X]).eval z / (denPoly n : ℂ[X]).eval z)

def ker2 (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 3 * (1 + Complex.cos (Real.pi * z) ^ 2) / Complex.sin (Real.pi * z) ^ 3

def ker4 (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 5 * (5 + 18 * Complex.cos (Real.pi * z) ^ 2 + Complex.cos (Real.pi * z) ^ 4) /
    Complex.sin (Real.pi * z) ^ 5

def dens (n : ℕ) (y : ℝ) : ℂ :=
  wC n (gam n y) * ker4 (gam n y) * ((Mr n : ℂ) * ((eta : ℂ) + Complex.I))

section RootMeasure

variable {ι : Type} [Fintype ι]

def mult (w : ℝ → ι → ℝ) (n j : ℕ) (l : ι) : ℕ := ⌊(j : ℝ) * w ((j : ℝ) / Mr n) l / 2⌋₊

def fillDeg (w : ℝ → ι → ℝ) (n j : ℕ) : ℕ := j - 2 * ∑ l, mult w n j l

def quadF (a : ℂ) : ℝ[X] := X ^ 2 - C (2 * a.re) * X + C (‖a‖ ^ 2)

def Et (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) : ℝ[X] :=
  C (1 / ((2 * j).factorial : ℝ)) * (X - C (Mr n ^ 2)) ^ fillDeg w n j *
    ∏ l, quadF ((Mr n : ℂ) ^ 2 * ξ l) ^ mult w n j l

end RootMeasure

def ContourIdentityStmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ κ : ℂ, ‖κ‖ ≤ 1 ∧ ∀ P : ℝ[X], P.natDegree ≤ 2 * Nn n →
    IntegrableOn (fun y : ℝ => aeval (gam n y ^ 2) P * dens n y) (Ioi 0) ∧
    F n P = (κ * ∫ y in Ioi (0 : ℝ), aeval (gam n y ^ 2) P * dens n y).re

def DensContinuousStmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ContinuousOn (dens n) (Ici 0)

def DensBoundStmt : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
    ‖dens n y‖ ≤ Real.exp (Mr n * (Gfun y - Real.pi * y) + A * Real.log (Mr n) +
      A * Real.log (2 + y) + A)

def EtNatDegreeStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ), (∀ s l, 0 ≤ w s l) →
    (∀ s, ∑ l, w s l = 1) → ∀ n j : ℕ, (Et ξ w n j).natDegree = j

def EtBoundStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ), (∀ s l, 0 ≤ w s l) →
    (∀ s, ∑ l, w s l = 1) →
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j < Nn n → ∀ y : ℝ, 0 ≤ y →
      ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ≤
        Real.exp (2 * j * Real.log (Mr n) - Real.log ((2 * j).factorial) +
          (j / 2) * potential ξ (w (j / Mr n)) (zPt y ^ 2) + A * Real.log (2 + y) + A)

def LhsGrowthStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ), (∀ s l, 0 ≤ w s l) →
    (∀ s, ∑ l, w s l = 1) →
    ∃ c : ℝ, ∀ s ∈ Icc 0 Cc, ∀ y : ℝ, 0 ≤ y →
      Gfun y - Real.pi * y + s * potential ξ (w s) (zPt y ^ 2) ≤
        c + c * Real.log (2 + y) - Real.pi * y

def BasisChangeStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ), (∀ s l, 0 ≤ w s l) →
    (∀ s, ∑ l, w s l = 1) → ∀ n : ℕ, 1 ≤ n →
    ∃ T : Matrix (Fin (Nn n)) (Fin (Nn n)) ℝ, T.IsUpperTriangular ∧
      (∀ i j, i ≤ j → |T i j| ≤
        (Nn n : ℝ) * ((Nn n : ℝ) ^ 4 * (1 + ∑ l, ‖ξ l‖)) ^ (j.val - i.val)) ∧
      ∀ j : Fin (Nn n), (basisE j.val : ℝ[X]) = ∑ k : Fin (Nn n), T k j • Et ξ w n k.val

def RiemannRowsStmt : Prop :=
  ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 Cc) →
    Tendsto (fun n : ℕ => (1 / Mr n) * ∑ j ∈ Finset.range (Nn n), g (j / Mr n)) atTop
      (𝓝 (∫ s in (0 : ℝ)..Cc, g s))

end Beta38.Analytic.CO
