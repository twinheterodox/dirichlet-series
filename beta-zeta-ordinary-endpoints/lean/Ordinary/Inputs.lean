module

public import Ordinary.Frame
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
noncomputable section
namespace Ordinary
open Finset

abbrev Dyadic := ℚ_[2]
abbrev GroupData (N : ℕ) := Dyadic → (Fin N → Dyadic) → Prop

def eigen {N : ℕ} (t : Dyadic) (i : Fin N) := t^(i.val+1)

/-- Coordinates of the actual arithmetic image in the bases of the extensions,
before Zariski closure. The first coordinate is the cyclotomic character. -/
def Arithmetic {N : ℕ} (H : GroupData N) : Prop :=
  {t | ∃ v, H t v}.Infinite ∧ H 1 0 ∧
  (∀ t v, H t v → t ≠ 0 ∧ H t⁻¹ (fun i ↦ -(eigen t⁻¹ i * v i))) ∧
  ∀ t v s w, H t v → H s w → H (t*s) (fun i ↦ v i + eigen t i * w i)

def action {N : ℕ} (t : Dyadic) (v : Fin N → Dyadic) (i : Fin N)
    (s : Dyadic × Dyadic) := (s.1,v i*s.1+eigen t i*s.2)

def endpointRatio : ℂ := (1-(-1:ℂ))/(1-Complex.I)

/-- Integral Kummer comparison for the two endpoints. A coboundary with integral
coordinate gives a power in the Gaussian rationals at every finite level. -/
def Kummer {N : ℕ} (H : GroupData N) :=
  ∀ i : Fin N, i.val = 0 → ∀ (s : ℕ) (c : Dyadic), ‖c‖ ≤ 1 →
    (∀ t v, H t v → ((2:ℕ):Dyadic)^s * v i = c-t*c) →
    ∀ h : ℕ, ∃ x y : ℚ, ((x:ℂ)+y*Complex.I)^(2^h:ℕ) = endpointRatio^(2^s:ℕ)

/-- Injectivity of the realization of degree-one extension classes at
indices at least two, expressed for sections of the framed extensions. -/
def Injectivity {N : ℕ} (H : GroupData N) (d : Fin N → ℂ) :=
  ∀ i : Fin N, 0 < i.val → ∀ s : Dyadic × Dyadic, s.1=1 →
    (∀ t v, H t v → action t v i s = s) →
    ∃ r : ℚ × ℚ, comparePair i.val (d i) r = (1,0)

def imagePoint {N : ℕ} (t : Dyadic) (v : Fin N → Dyadic) : Option (Fin N) → Dyadic
  | none => t
  | some i => v i

def DenseImage {N : ℕ} (H : GroupData N) : Prop :=
  ∀ P : MvPolynomial (Option (Fin N)) Dyadic,
    (∀ t v, H t v → MvPolynomial.eval (imagePoint t v) P = 0) → P=0

def entries {N : ℕ} (d : Fin N → ℂ) : Set ℂ :=
  {tau,0,1} ∪ Set.range d ∪ Set.range (fun i : Fin N ↦ tau^(i.val+1))

/-- The external period orbit bound in the special case of a dense
image in the torus and N additive coordinates. -/
def OrbitBound {N : ℕ} (H : GroupData N) (d : Fin N → ℂ) : Prop :=
  DenseImage H → (↑(N+1) : Cardinal) ≤
    Algebra.trdeg AlgC ↥(IntermediateField.adjoin AlgC (entries d))

def SectionThree : Prop :=
  ∀ (N : ℕ) (d : Fin N → ℂ), (∀ i, Framed i.val (d i)) →
    ∃ H : GroupData N, Arithmetic H ∧ Kummer H ∧ Injectivity H d ∧ OrbitBound H d

end Ordinary
