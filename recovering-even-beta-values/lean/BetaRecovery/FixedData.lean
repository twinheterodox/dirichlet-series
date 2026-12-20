module

public import BetaRecovery.Definitions

@[expose] public section
noncomputable section
namespace BetaRecovery
open Polynomial Finset Filter

def rest (q a : ℕ) := ∏ b ∈ (range 481).erase a, block q b

/-- The numerator of the principal part at the pole indexed by a. -/
def localPart (q : ℕ) (c : ℕ → ℕ → ℚ) (a : ℕ) : ℚ[X] :=
  ∑ i ∈ range (q*B a), C (c a (i+1)) * linear a ^ (q*B a - (i+1))

def fixedTable (q : ℕ) (c : ℕ → ℕ → ℚ) : Table := ⟨481,18*q,c⟩

/-- Exact finite polynomial congruences and coefficient checks, with zero padding. -/
def localData (q : ℕ) (c : ℕ → ℕ → ℚ) : Prop :=
  ∀ a ∈ range 481,
    block q a ∣ numerator^q - localPart q c a * rest q a ∧
    (∀ i ∈ range (36*q), q*B a ≤ i → c a (i+1) = 0) ∧
    (∀ i ∈ range (36*q), c (480-a) (i+1) = (-1:ℚ)^(i+1) * c a (i+1))

def rationalPoly (A : ℤ[X]) (d : ℕ) :=
  C (d:ℚ)⁻¹ * A.map (Int.castRingHom ℚ)

def rowData (q : ℕ) (c : ℕ → ℕ → ℚ) (A : ℤ[X]) (d k : ℕ) : Prop :=
  0 < d ∧ A.natDegree ≤ k ∧
  ∀ j < 18*q, (rationalPoly A d).coeff j = signed (fixedTable q c) (2*j+1)

end BetaRecovery
