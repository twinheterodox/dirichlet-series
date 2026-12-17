module

public import Mathlib

@[expose] public section
noncomputable section
namespace BetaRecovery
open Filter Topology Finset Matrix Polynomial

def beta (s : ℕ) : ℝ := ∑' j : ℕ, (-1:ℝ)^j / (2*j+1:ℝ)^s

def scale (j : ℕ) : ℚ := 2^(2*j+2) * (Nat.factorial (2*j+1) : ℚ)

def window (h n : ℕ) : Fin n → ℝ := fun i => beta (2*(h+i.val)+2)

/-- The first e rows are shifts of P. The last d are shifts of Q. -/
def rows (P Q : ℚ[X]) (d e : ℕ) := (Q.sylvester P e d)ᵀ

def transform (P Q : ℚ[X]) (d e h : ℕ) :=
  rows P Q d e * diagonal (fun i : Fin (e+d) => scale (h+i.val))

def act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :=
  (A.map (algebraMap ℚ ℝ)) *ᵥ x

def endpoint {n : ℕ} (a : Fin n → ℚ) : Fin n → ℝ := fun i => (a i : ℝ)

/-- At a+1/2 to the left of zero, use pole order i+1 and numerator i!. -/
def pole (i a : ℕ) (x : ℝ) : ℝ := i.factorial / (x + (a + 1/2 : ℝ))^(i+1)

structure Table where
  width : ℕ
  depth : ℕ
  c : ℕ → ℕ → ℚ

def weight (t : Table) (i a : ℕ) := t.c a (i+1) / (i.factorial : ℚ)

def signed (t : Table) (i : ℕ) :=
  ∑ a ∈ range t.width, weight t i a * (-1:ℚ)^a

def layer (t : Table) (i : ℕ) (x : ℝ) :=
  ∑ a ∈ range t.width, (weight t i a : ℝ) * pole i a x

def fractions (t : Table) (x : ℝ) :=
  ∑ j ∈ range t.depth, (layer t (2*j) x + layer t (2*j+1) x)

def presents (t : Table) (P : ℚ[X]) :=
  P.natDegree < t.depth ∧ ∀ j < t.depth,
    signed t (2*j) = 0 ∧ signed t (2*j+1) = P.coeff j

def partialSum (F : ℝ → ℝ) (h M : ℕ) :=
  ∑ m ∈ range M, (-1:ℝ)^m * iteratedDeriv (2*h) F m

def J (t : Table) (h : ℕ) := limUnder atTop (partialSum (fractions t) h)

def V (h : ℕ) := (scale h : ℝ) * beta (2*h+2)

def row (P : ℚ[X]) (h : ℕ) :=
  ∑ j ∈ range (P.natDegree+1), (P.coeff j : ℝ) * V (h+j)

def observations (t u : Table) (d e h k : ℕ) : Fin (e+d) → ℝ :=
  Fin.append (fun i : Fin e => J t (h+i.val)) (fun i : Fin d => J u (h+i.val+k))

def recovers (P Q : ℚ[X]) (d e h : ℕ) (y : Fin (e+d) → ℝ) : Prop :=
  IsUnit (transform P Q d e h).det ∧ ∃ a : Fin (e+d) → ℚ,
    y = endpoint a + act (transform P Q d e h) (window h (e+d)) ∧
    window h (e+d) = act (transform P Q d e h)⁻¹ (y - endpoint a)

end BetaRecovery
