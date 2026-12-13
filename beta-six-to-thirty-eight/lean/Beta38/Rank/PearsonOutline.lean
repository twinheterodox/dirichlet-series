module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonOutline.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

def CPartPearsonAllProp : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n → ∀ (k : ℕ), 3 ≤ k → ∀ (q : K[X]),
    physL (cPart n k : K[X] →ₗ[K] K) (pearsonOp (Bpoly n) q) = 0

def RPartPearsonProp : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n → ∀ q : K[X], q.natDegree + 20 ≤ 2 * Nn n →
    physL (rPart n : K[X] →ₗ[K] K) (pearsonOp (Bpoly n) q) = 0

def CPartFinitePearsonProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 3 ≤ k → ∃ U : ℝ[X] →ₗ[ℝ] ℝ, IsFinitePearson (Bpoly n) U ∧
    liftedInitialMoments U = initialMoments (physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ))

def ComplexifyProp : Prop :=
  ∀ n : ℕ, ∀ U : ℝ[X] →ₗ[ℝ] ℝ, IsFinitePearson (Bpoly n) U →
    ∃ Uc : ℂ[X] →ₗ[ℂ] ℂ, IsFinitePearson (Bpoly n) Uc ∧
      ∀ j, liftedInitialMoments Uc j = ((liftedInitialMoments U j : ℝ) : ℂ)

def FinitePearsonComplexDimProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (V : Submodule ℂ (ℂ[X] →ₗ[ℂ] ℂ)) (f : V →ₗ[ℂ] (Fin 17 → ℂ)),
    Function.Injective f ∧ ∀ U : ℂ[X] →ₗ[ℂ] ℂ, IsFinitePearson (Bpoly n) U → U ∈ V

end Beta38.Rank
