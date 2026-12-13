module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Outline.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Ident.Laurent

@[expose] public section

noncomputable section

namespace Beta38.Ident

open Polynomial

abbrev window (n : ℕ) : Finset ℤ := Finset.Ico (-(bN n : ℤ)) (bN n)

abbrev kappa {K : Type*} [Field K] [CharZero K] (n : ℕ) (P : K[X]) (c : ℤ) (l : ℕ) : K :=
  coeffAt (halfPt c) (-(l : ℤ)) (testRat n P)

def PartialFractionsProp (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : K[X], P.natDegree ≤ 2 * Nn n →
    testRat n P = ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, kappa n P c l • ratPole (halfPt c) l

def KappaReflectProp (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : K[X], P.natDegree ≤ 2 * Nn n → ∀ c ∈ window n, ∀ l ∈ Finset.Icc 1 34,
    kappa n P (-c - 1) l = (-1 : K) ^ (l + 1) * kappa n P c l

def IteratedDerivProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : ℝ[X], P.natDegree ≤ 2 * Nn n → ∀ m : ℕ, bN n < m →
    iteratedDeriv 4 (testFn n P) (m : ℝ) / 24 =
      ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34,
        kappa n P c l * ((l + 3).choose 4 : ℝ) / ((m : ℝ) - halfPt c) ^ (l + 4)

def BetaTailProp : Prop :=
  ∀ b : ℕ, ∀ c : ℤ, c < b → ∀ s : ℕ, 2 ≤ s →
    HasSum (fun r : ℕ => (-1 : ℝ) ^ (r + b + 1) / (((r + b + 1 : ℕ) : ℝ) - halfPt c) ^ s)
      ((-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ s *
        (BetaIrr.dirichletBeta s - partialBeta ((b : ℤ) - c).toNat s))

def FRawProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : ℝ[X], P.natDegree ≤ 2 * Nn n →
    F n P = ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, kappa n P c l *
      ((-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℝ) *
        (BetaIrr.dirichletBeta (l + 4) - partialBeta ((bN n : ℤ) - c).toNat (l + 4)))

def MapProp : Prop :=
  (∀ n : ℕ, ∀ P : ℚ[X], rPart n (P.map (algebraMap ℚ ℝ)) = ((rPart (K := ℚ) n P : ℚ) : ℝ)) ∧
  (∀ n j : ℕ, ∀ P : ℚ[X], cPart n j (P.map (algebraMap ℚ ℝ)) = ((cPart (K := ℚ) n j P : ℚ) : ℝ)) ∧
  (∀ i : ℕ, (basisE (K := ℚ) i).map (algebraMap ℚ ℝ) = basisE (K := ℝ) i)

end Beta38.Ident
