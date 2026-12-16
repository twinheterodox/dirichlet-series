module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

@[expose] public noncomputable section
namespace Ordinary

section
open Complex Real Filter Finset

def beta (k : ℕ) : ℝ := ∑' n : ℕ, (-1 : ℝ)^n / (2*(n:ℝ)+1)^k

def zeta (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^k

def entry : ℕ → ℝ
  | 0 => Real.pi
  | 1 => Real.log 2
  | n+2 => if Even (n+2) then beta (n+2) else zeta (n+2)

def tau : ℂ := 2 * (Real.pi : ℂ) * I

def turn (m : ℕ) : ℂ := tau * (m - (1:ℂ)/4)

def liftPath (m : ℕ) (t : ℝ) : ℂ := (t : ℂ) * (t - 1 + turn m)

def path (m : ℕ) (t : ℝ) : ℂ := -Complex.exp (liftPath m t)

def form (z : ℝ → ℂ) (a : Bool) (t : ℝ) : ℂ :=
  (if a then z t else 1 - z t)⁻¹ * deriv z t

def integral (z : ℝ → ℂ) : List Bool → ℝ → ℂ
  | [], _ => 1
  | a :: l, t => ∫ s in (0 : ℝ)..t, form z a s * integral z l s

def polylog : ℕ → ℂ → ℂ
  | 0, z => -Complex.log (1-z)
  | n+1, z => ∑' j : ℕ, z^j / (j : ℂ)^(n+2)

def difference (n : ℕ) := polylog n I - polylog n (-1)

def weight (n m : ℕ) : ℚ :=
  (Lagrange.basis (range (n+1)) (fun j : ℕ => (j:ℚ)) m).eval (1/4)

def average (n : ℕ) (l : List Bool) : ℂ :=
  ∑ m ∈ range (n+1), (weight n m : ℂ) * integral (path m) l 1

end

section
open Complex Finset

def pureWord (j : ℕ) := List.replicate j true

def mixedWord (n : ℕ) := pureWord n ++ [false]

end

section
open Complex Finset

def coeff (k : ℕ) : ℚ := (1 - 1/2^k)*(1 - 2/2^k)

end

section
open Complex Real

abbrev AlgC := ↥(algebraicClosure ℚ ℂ)

abbrev values (k : ℕ) : ℂ := entry k

end

section
open Complex Real Finset

abbrev Words := (ℕ → ℂ) × (ℕ → ℂ)

def joinWords (x y : Words) : Words :=
  (fun j => ∑ r ∈ range (j+1), x.1 r * y.1 (j-r),
   fun j => x.2 j * y.1 0 + ∑ r ∈ range (j+1), x.1 r * y.2 (j-r))

def window (n : ℕ) (v : Words) := ∀ j, 0 < j → j ≤ n → v.1 j = 0

def project (n : ℕ) (v : Words) := (v.1 0, v.2 n)

def graded (t : ℂ) (v : Words) : Words :=
  (fun j => t^j * v.1 j, fun j => t^(j+1) * v.2 j)

def averaged (n : ℕ) : Words :=
  (fun j => average n (pureWord j), fun j => average n (mixedWord j))

def Presented (n : ℕ) (d : ℂ) : Prop :=
  (∑ m ∈ range (n+1), weight n m) = 1 ∧ window n (averaged n) ∧
  project n (averaged n) = (1,d) ∧
  (∀ v, window n v → ∀ t, window n (graded t v) ∧
    project n (graded t v) = (v.1 0,t^(n+1)*v.2 n)) ∧
  ∀ x v y, window n x → x.1 0 = 1 → window n v → window n y → y.1 0 = 1 →
    window n (joinWords (joinWords x v) y) ∧
    project n (joinWords (joinWords x v) y) = (v.1 0,v.2 n + (x.2 n + y.2 n)*v.1 0)

end

section
open Finset

/-- Comparison in the Betti coordinates of a lift of 1 and the Tate generator. -/
def comparePair (n : ℕ) (d : ℂ) (s : ℚ × ℚ) : ℂ × ℂ :=
  ((s.1:ℂ),s.1*d+s.2*tau^(n+1))

def topWord (n : ℕ) : Words :=
  (0,fun j ↦ if j=n then tau^(n+1) else 0)

def liftPair (n : ℕ) (s : ℚ × ℚ) : Words :=
  (s.1:ℂ) • averaged n + (s.2:ℂ) • topWord n

/-- The stable window and its two-dimensional quotient. The action formulas
in Presented show that both the window and the kernel of projection in it
are stable under grading and the allowed path multipliers. -/
def Framed (n : ℕ) (d : ℂ) : Prop :=
  Presented n d ∧
  (∀ z : ℂ × ℂ, ∃ v, window n v ∧ project n v = z) ∧
  (∀ u v, window n u → window n v → ∀ t : ℂ,
    window n (u + t • v) ∧ project n (u + t • v) = project n u + t • project n v) ∧
  (∀ s, window n (liftPair n s) ∧ project n (liftPair n s) = comparePair n d s)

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

def SplitsAt {N : ℕ} (H : GroupData N) (i : Fin N) :=
  ∃ s : Dyadic × Dyadic, s.1=1 ∧ ∀ t v, H t v → action t v i s = s

open Complex

theorem quotient_matrix (n : ℕ) : Framed n (difference n) := by sorry

theorem endpoints : endpointRatio = 1+I := by sorry

theorem gaussian_obstruction (s : ℕ) (x y : ℚ) :
    ((x:ℂ)+y*I)^(2^(s+1):ℕ) ≠ (1+I)^(2^s:ℕ) := by sorry

theorem no_section {N : ℕ} {H : GroupData N} (h : Kummer H) (hj : Injectivity H (fun i ↦ difference i.val))
    (i : Fin N) : ¬SplitsAt H i := by sorry

theorem arithmetic_density {N : ℕ} (H : GroupData N) (ha : Arithmetic H) (hk : Kummer H)
    (hi : Injectivity H (fun i ↦ difference i.val)) : DenseImage H := by sorry

theorem matrix_field {N : ℕ} (d : Fin N → ℂ) :
    IntermediateField.adjoin AlgC (entries d) =
      IntermediateField.adjoin AlgC (insert tau (Set.range d)) := by sorry

theorem orbit_lower (h : SectionThree) (N : ℕ) :
    (↑(N+1) : Cardinal) ≤ Algebra.trdeg AlgC
      ↥(IntermediateField.adjoin AlgC (insert tau (Set.range (fun i : Fin N => difference i.val)))) := by sorry

end

section
open Complex Filter Polynomial KaehlerDifferential

def iterateForms {A : Type} (c : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | l :: w, t => ∫ s in (0 : ℝ)..t, (l.map (fun p =>
      c s p.1 * deriv (fun u => c u p.2) s)).sum * iterateForms c w s

def periods : IntermediateField AlgC ℂ :=
  IntermediateField.adjoin AlgC {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra AlgC A)
    (_ : Algebra.Smooth AlgC A) (c : ℝ → A →ₐ[AlgC] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄AlgC] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i+1) ∧ ∀ f,
        ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))) ∧
    (∀ f, c 0 f ∈ algebraicClosure ℚ ℂ) ∧ (∀ f, c 1 f ∈ algebraicClosure ℚ ℂ) ∧
    ∃ l, z = iterateForms (fun s => c s) l 1}

def mu (ξ : ℝ) : EReal :=
   ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)

def Approximation : Prop := ∀ ξ : ℝ, (ξ:ℂ) ∈ periods → Irrational ξ → mu ξ = ((2:ℕ):EReal)

end

section
open Complex Real MvPolynomial

abbrev AlgR := ↥(algebraicClosure ℚ ℝ)

end

section
open Finset Polynomial Complex

theorem winding (n : ℕ) :
    (∑ m ∈ range (n+1), weight n m) = 1 ∧
    (∀ j, 0 < j → j ≤ n → average n (pureWord j) = 0) ∧
    average n (mixedWord n) = difference n := by sorry

theorem minimal (n : ℕ) (s : Finset ℤ) (a : ℤ → ℚ)
    (h : ∀ f : ℚ[X], f.natDegree ≤ n → ∑ m ∈ s, a m * f.eval (m:ℚ) = f.eval (1/4)) :
    n+1 ≤ s.card := by sorry

end

section
open Complex Real Finset

theorem extension (n : ℕ) : Presented n (difference n) := by sorry

end

section
open Complex Finset

theorem parity (n : ℕ) :
    difference (n+1) = (coeff (n+2):ℂ) * zeta (n+2) + I * beta (n+2) := by sorry

end

section
open Complex Real

theorem nonsplit (n : ℕ) (q : ℚ) : difference n ≠ (q:ℂ) * tau^(n+1) := by sorry

end

section
open Complex Real

theorem fields_eq (N : ℕ) :
    IntermediateField.adjoin AlgC (insert tau (Set.range (fun i : Fin N => difference i.val))) =
    IntermediateField.adjoin AlgC (Set.range (fun i : Fin (N+1) => values i.val)) := by sorry

theorem independent (h : SectionThree) : AlgebraicIndependent AlgC values := by sorry

end

section
open Complex Real MvPolynomial

theorem entry_period (n : ℕ) : values n ∈ periods := by sorry

theorem catalan (hi : Irrational (beta 2)) (ha : Approximation) : mu (beta 2) = 2 := by sorry

theorem rational (h : SectionThree) (ha : Approximation) {n : ℕ}
    (σ : Fin n → ℕ) (hs : Function.Injective σ)
    (A B : MvPolynomial (Fin n) AlgR) (hb : B ≠ 0) (hn : ∀ c : AlgR, A ≠ C c * B) :
    aeval (entry ∘ σ) B ≠ 0 ∧
    Transcendental ℚ (aeval (entry ∘ σ) A / aeval (entry ∘ σ) B) ∧
    mu (aeval (entry ∘ σ) A / aeval (entry ∘ σ) B) = 2 := by sorry

theorem ratio (h : SectionThree) (ha : Approximation) :
    Transcendental ℚ (beta 2 / zeta 3) ∧ mu (beta 2 / zeta 3) = 2 := by sorry

end

end Ordinary
