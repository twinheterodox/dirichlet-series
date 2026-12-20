module

public import Mathlib

/-!
# Recovery from alternating sums of even derivatives

The data are finite rational partial fractions with negative
half-integer poles. The hypotheses give the signed pole coefficients,
degree and coprimality. The sums use ordinary partial sums in natural
order, including for simple poles. No affine evaluation is assumed.

The last four statements use the fixed rational function in equation (1).
They take explicit finite arithmetic checks as hypotheses. Only the last
uses algebraic independence of the positive even beta values.
-/

@[expose] public section
noncomputable section
namespace BetaRecovery
open Filter Topology Finset Matrix Polynomial

def beta (s : ℕ) : ℝ := ∑' j : ℕ, (-1:ℝ)^j / (2*j+1:ℝ)^s

def scale (j : ℕ) : ℚ := 2^(2*j+2) * (Nat.factorial (2*j+1) : ℚ)

def window (h n : ℕ) : Fin n → ℝ := fun i => beta (2*(h+i.val)+2)

def rows (P Q : ℚ[X]) (d e : ℕ) := (Q.sylvester P e d)ᵀ

def transform (P Q : ℚ[X]) (d e h : ℕ) :=
  rows P Q d e * diagonal (fun i : Fin (e+d) => scale (h+i.val))

def act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :=
  (A.map (algebraMap ℚ ℝ)) *ᵥ x

def endpoint {n : ℕ} (a : Fin n → ℚ) : Fin n → ℝ := fun i => (a i : ℝ)

/-- The normalized pole has order i+1 and numerator i!. -/
def pole (i a : ℕ) (x : ℝ) : ℝ := i.factorial / (x + (a + 1/2 : ℝ))^(i+1)

/-- c a k is the coefficient at pole −a−1/2 of order k, for a < width and 1 ≤ k ≤ 2·depth. -/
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

/-- e sums from the first table starting at order 2h, then d from the second starting at order 2(h+k). -/
def observations (t u : Table) (d e h k : ℕ) : Fin (e+d) → ℝ :=
  Fin.append (fun i : Fin e => J t (h+i.val)) (fun i : Fin d => J u (h+i.val+k))

def recovers (P Q : ℚ[X]) (d e h : ℕ) (y : Fin (e+d) → ℝ) : Prop :=
  IsUnit (transform P Q d e h).det ∧ ∃ a : Fin (e+d) → ℚ,
    y = endpoint a + act (transform P Q d e h) (window h (e+d)) ∧
    window h (e+d) = act (transform P Q d e h)⁻¹ (y - endpoint a)

/-- Lemma 2, convergence and the rational affine row formula. -/
theorem evaluation (t : Table) (P : ℚ[X]) (hp : presents t P) (h : ℕ) :
    ∃ r : ℚ, Tendsto (partialSum (fractions t) h) atTop (𝓝 ((r:ℝ) + row P h)) := by
  sorry

/-- Lemma 3, inversion at every starting order and every pair of degrees. -/
theorem recovery (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (d e : ℕ) (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hc : IsCoprime P Q) (h : ℕ) :
    recovers P Q d e h (observations t u d e h 0) := by
  sorry

/-- Degrees 16 and 34, including the formula for Catalan’s constant. -/
theorem fifty_values (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q) :
    (∀ h, recovers P Q 16 34 h (observations t u 16 34 h 0)) ∧
    ∃ a : Fin 50 → ℚ, beta 2 = ∑ j : Fin 50, ((transform P Q 16 34 0)⁻¹ 0 j : ℝ) *
      (observations t u 16 34 0 0 j - a j) := by
  sorry

/-- The shifted system of size 51, starting at orders two and four. -/
theorem original_orders (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (h0 : P.coeff 0 ≠ 0) :
    recovers P (X*Q) 16 35 1 (observations t u 16 35 1 1) := by
  sorry

/-- The higher sums and beta values from 4 onward generate the same rational subspace together with 1. -/
theorem all_orders (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (h0 : P.coeff 0 ≠ 0) (K : Submodule ℚ ℝ) (h1 : 1 ∈ K) :
    (∀ h : ℕ, J t (h+1) ∈ K ∧ J u (h+2) ∈ K) ↔
      ∀ h : ℕ, beta (2*h+4) ∈ K := by
  sorry

/-- The finite shifted system and either qualifying order-zero sum recover Catalan’s constant. -/
theorem restore (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (p0 : P.coeff 0 ≠ 0)
    (K : Submodule ℚ ℝ) (h1 : 1 ∈ K) (hy : ∀ i, observations t u 16 35 1 1 i ∈ K)
    (hz : J t 0 ∈ K ∨ (Q.coeff 0 ≠ 0 ∧ J u 0 ∈ K)) : beta 2 ∈ K := by
  sorry

def kappas : Finset ℕ := {1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}

def B (a : ℕ) := 8 + (kappas.filter (fun k => 3*k ≤ min a (480-a))).card

def linear (a : ℕ) : ℚ[X] := X + C ((a:ℚ) + 1/2)

def numerator : ℚ[X] := (C 2 * X + C 481) *
  (∏ j ∈ range 1602, (X - C ((j:ℚ)-1041)))^3

def block (q a : ℕ) := linear a ^ (q * B a)

def denom (q : ℕ) := ∏ a ∈ range 481, block q a

def kernel (x : ℝ) := aeval x numerator / aeval x (denom 1)

def actual (q h : ℕ) := limUnder atTop (partialSum (fun x => kernel x ^ q) h)

def shifted : Fin 51 → ℝ :=
  Fin.append (fun i : Fin 35 => actual 1 (1+i.val)) (fun i : Fin 16 => actual 2 (1+i.val+1))

def sumField := IntermediateField.adjoin ℚ
  (Set.range (fun h => actual 1 (h+1)) ∪ Set.range (fun h => actual 2 (h+2)))

def evenValues (i : ℕ) := beta (2*i+2)

def tailField := IntermediateField.adjoin ℚ (evenValues '' Set.Ioi 0)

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

/-- Residues in the original variable, after clearing each row's denominators. -/
def residues (A D : ℤ[X]) : Prop :=
  (A.coeff 0 : ZMod 10007) = 4659 ∧ (A.coeff 16 : ZMod 10007) = 7959 ∧
  (D.coeff 0 : ZMod 10007) = 6079 ∧ (D.coeff 34 : ZMod 10007) = 8855 ∧
  ((A.resultant D 16 34 : ℤ) : ZMod 10007) = 8627

/-- Ordinary convergence and the affine formula for the actual kernel powers. -/
theorem fixed_evaluation (q h k d : ℕ) (c : ℕ → ℕ → ℚ) (A : ℤ[X])
    (hq : 0 < q) (hk : k < 18*q) (hc : localData q c) (ha : rowData q c A d k) :
    ∃ r : ℚ, Tendsto (partialSum (fun x => kernel x ^ q) h) atTop
      (𝓝 ((r:ℝ) + row (rationalPoly A d) h)) := by
  sorry

/-- The specified 51 sums recover the 51 beta values and either zeroth sum restores G. -/
theorem fixed_window (c f : ℕ → ℕ → ℚ) (A D : ℤ[X]) (d e : ℕ)
    (hc : localData 1 c) (hf : localData 2 f)
    (ha : rowData 1 c A d 16) (hb : rowData 2 f D e 34) (hr : residues A D) :
    recovers (rationalPoly A d) (X*rationalPoly D e) 16 35 1 shifted ∧
    ∀ K : Submodule ℚ ℝ, 1 ∈ K → (∀ i, shifted i ∈ K) →
      (actual 1 0 ∈ K ∨ actual 2 0 ∈ K) → beta 2 ∈ K := by
  sorry

/-- Equality of rational spans with 1, and of the fields generated by the two lists. -/
theorem fixed_orders (c f : ℕ → ℕ → ℚ) (A D : ℤ[X]) (d e : ℕ)
    (hc : localData 1 c) (hf : localData 2 f)
    (ha : rowData 1 c A d 16) (hb : rowData 2 f D e 34) (hr : residues A D) :
    (∀ K : Submodule ℚ ℝ, 1 ∈ K →
      ((∀ j, actual 1 (j+1) ∈ K ∧ actual 2 (j+2) ∈ K) ↔ ∀ i, beta (2*i+4) ∈ K)) ∧
    sumField = tailField := by
  sorry

/-- Goel's joint independence statement is an extra input only here. -/
theorem catalan_transcendental (c f : ℕ → ℕ → ℚ) (A D : ℤ[X]) (d e : ℕ)
    (hc : localData 1 c) (hf : localData 2 f)
    (ha : rowData 1 c A d 16) (hb : rowData 2 f D e 34) (hr : residues A D)
    (goel : AlgebraicIndependent ℚ evenValues) :
    Transcendental sumField (beta 2) := by
  sorry

end BetaRecovery
