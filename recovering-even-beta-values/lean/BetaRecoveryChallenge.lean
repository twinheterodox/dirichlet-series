module
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace BetaRecovery
open Matrix Polynomial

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

theorem first_rows (P Q : ℚ[X]) (d e : ℕ) (i : Fin e) (j : Fin (e+d)) :
    rows P Q d e (Fin.castAdd d i) j =
      if j.val ∈ Set.Icc i.val (i.val+d) then P.coeff (j.val-i.val) else 0 := by
  sorry

theorem second_rows (P Q : ℚ[X]) (d e : ℕ) (i : Fin d) (j : Fin (e+d)) :
    rows P Q d e (Fin.natAdd e i) j =
      if j.val ∈ Set.Icc i.val (i.val+e) then Q.coeff (j.val-i.val) else 0 := by
  sorry

theorem shifted_coprime {P Q : ℚ[X]} (hc : IsCoprime P Q) (h0 : P.coeff 0 ≠ 0) :
    IsCoprime P (X*Q) := by
  sorry

theorem invertible {P Q : ℚ[X]} {d e : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hc : IsCoprime P Q) (h : ℕ) : IsUnit (transform P Q d e h).det := by
  sorry

theorem inverse_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hu : IsUnit A.det)
    (a : Fin n → ℚ) (x y : Fin n → ℝ) :
    y = endpoint a + act A x ↔ x = act A⁻¹ (y - endpoint a) := by
  sorry

theorem fifty {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (h : ℕ) (a : Fin 50 → ℚ) (y : Fin 50 → ℝ)
    (hy : y = endpoint a + act (transform P Q 16 34 h) (window h 50)) :
    window h 50 = act (transform P Q 16 34 h)⁻¹ (y - endpoint a) := by
  sorry

theorem catalan {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (a : Fin 50 → ℚ) (y : Fin 50 → ℝ)
    (hy : y = endpoint a + act (transform P Q 16 34 0) (window 0 50)) :
    beta 2 = ∑ j : Fin 50, ((transform P Q 16 34 0)⁻¹ 0 j : ℝ) * (y j - a j) := by
  sorry

theorem shifted_window {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (h0 : P.coeff 0 ≠ 0) (a : Fin 51 → ℚ) (y : Fin 51 → ℝ)
    (hy : y = endpoint a + act (transform P (X*Q) 16 35 1) (window 1 51)) :
    window 1 51 = act (transform P (X*Q) 16 35 1)⁻¹ (y - endpoint a) := by
  sorry

theorem alternating_telescoping (H : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (-1:ℝ)^j * (H j + H (j+1))) = H 0 - (-1:ℝ)^m*H m := by
  sorry

theorem odd_poles {n : ℕ} (hn : Even n) (c : ℕ → ℚ)
    (flip : ∀ j ≤ n, c (n-j) = - c j) :
    (∑ j ∈ Finset.range (n+1), (-1:ℚ)^j * c j) = 0 := by
  sorry

end BetaRecovery
