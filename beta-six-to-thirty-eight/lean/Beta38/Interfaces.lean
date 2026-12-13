module

/- Adapted from beta-4-22-irrationality, Beta22/Interfaces.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Defs

@[expose] public section

noncomputable section

namespace Beta38

open Filter Topology Polynomial

def FExpansionProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : ℝ[X], P.natDegree ≤ 2 * Nn n →
    F n P = rPart n P + ∑ j ∈ Finset.Icc 3 19, BetaIrr.dirichletBeta (2 * j) * cPart n j P

def RankProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ rows cols : Fin (Kn n) ↪ Fin (Nn n), ((Hmat n).submatrix rows cols).det ≠ 0

def AnalyticProp (A : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto (fun n : ℕ => E n / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n),
      |((Hmat n).submatrix rows cols).det| ≤ Real.exp ((1000 * (n : ℝ)) ^ 2 * A + E n)

def ArithProp (P : ℝ) : Prop :=
  (∀ j ∈ Finset.Icc 3 19, ∃ q : ℚ, BetaIrr.dirichletBeta (2 * j) = q) →
    ∀ᶠ n : ℕ in atTop, ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n),
      ((Hmat n).submatrix rows cols).det ≠ 0 →
        (1000 * (n : ℝ)) ^ 2 * P ≤ Real.log |((Hmat n).submatrix rows cols).det|

end Beta38
