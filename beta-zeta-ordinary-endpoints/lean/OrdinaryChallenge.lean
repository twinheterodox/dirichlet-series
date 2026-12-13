module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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

abbrev Dyadic := AlgebraicClosure ℚ_[2]

abbrev GroupData (N : ℕ) := Dyadic → (Fin N → Dyadic) → Prop

def eigen {N : ℕ} (t : Dyadic) (i : Fin N) := t^(i.val+1)

def Blocks {N : ℕ} (H : GroupData N) (V : Submodule Dyadic (Fin N → Dyadic)) : Prop :=
  (∀ t, t ≠ 0 → ∃ v, H t v) ∧
  (∀ v, v ∈ V ↔ H 1 v) ∧
  (∀ t v s w, H t v → H s w → H (t*s) (fun i => v i + eigen t i * w i)) ∧
  ∀ t v w, H t v → H t w → v-w ∈ V

def SplitsAt {N : ℕ} (H : GroupData N) (i : Fin N) :=
  ∃ c : Dyadic, ∀ t v, H t v → v i = c * (eigen t i - 1)

def Transfer {N : ℕ} (H : GroupData N) (d : Fin N → ℂ) : Prop :=
  ∀ i, SplitsAt H i →
    if i.val = 0 then ∃ s : ℕ, ∀ h : ℕ, (2:ℕ)^h ∣ 2^s
    else ∃ q : ℚ, d i = (q:ℂ) * tau^(i.val+1)

def SectionThree : Prop :=
  ∀ (N : ℕ) (d : Fin N → ℂ), (∀ i, Presented i.val (d i)) →
    ∃ (H : GroupData N) (V : Submodule Dyadic (Fin N → Dyadic)),
      Blocks H V ∧ Transfer H d ∧
      (↑(Module.finrank Dyadic V + 1) : Cardinal) ≤
        Algebra.trdeg AlgC ↥(IntermediateField.adjoin AlgC (insert tau (Set.range d)))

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
