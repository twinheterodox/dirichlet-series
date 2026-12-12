module

public import UniformBeta.Numeric
public import UniformBeta.Scale
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric
open Polynomial
set_option exponentiation.threshold 2048

theorem base_pos : 0 < B := by decide

theorem eval_decompose (p : ℕ[X]) (x : ℕ) :
    p.eval x = p.coeff 0 + x * p.divX.eval x := by
  have h := congrArg (eval x) (divX_mul_X_add p)
  rw [eval_add,eval_mul,eval_X,eval_C,mul_comm,add_comm] at h
  exact h.symm

theorem unpack (p : ℕ[X]) (hs : p.eval 1 < B) (n : ℕ) :
    p.eval B / B^n % B = p.coeff n := by
  induction n generalizing p with
  | zero =>
    rw [eval_decompose p 1,one_mul] at hs
    rw [pow_zero,Nat.div_one,eval_decompose p B,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : p.coeff 0 < B)]
  | succ n ih =>
    rw [eval_decompose p 1,one_mul] at hs
    rw [pow_succ', ← Nat.div_div_eq_div_mul,eval_decompose p B,
      Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (by omega : p.coeff 0 < B),
      zero_add,ih p.divX (by omega),coeff_divX]

theorem extract (p : ℕ[X]) (hs : p.eval 1 < B) (n : ℕ) :
    digit (p.eval B) n = p.coeff n % 67 := by
  have hx : 2^(1792*n) = B^n := pow_mul 2 1792 n
  rw [digit,Nat.shiftRight_eq_div_pow,hx,unpack p hs]

def small (p : ℕ[X]) (x z t : ℕ) : ℕ[X] :=
  p * (1 + C 66 * X) ^ (x%67) * (1 + X) ^ (z%67) *
    (C 64 + X) ^ (z%67) * (C 65 + X) ^ (t%67)

theorem small_degree (p : ℕ[X]) (h : p.natDegree ≤ 3) (x z t : ℕ) :
    (small p x z t).natDegree ≤ 267 := by
  unfold small
  have h1 : (1 + C 66 * X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (1 + X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h3 : (C 64 + X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h4 : (C 65 + X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have g {f : ℕ[X]} (n : ℕ) (hf : f.natDegree ≤ 1) :
      (f^(n%67)).natDegree ≤ 66 := by
    apply (natDegree_pow_le_of_le _ hf).trans
    omega
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le h (g x h1)) (g z h2)) (g z h3)) (g t h4)

theorem small_bound (p : ℕ[X]) (h : p.eval 1 ≤ 264) (x z t : ℕ) :
    (small p x z t).eval 1 < B := by
  simp only [small,eval_mul,eval_add,eval_pow,eval_one,eval_C,eval_X,mul_one]
  apply lt_of_le_of_lt _ (show 264 * 67^66 * 67^66 * 67^66 * 67^66 < B by decide)
  gcongr <;> omega

def slice (p : ℕ[X]) (n : ℕ) : ℕ[X] :=
  C (p.coeff n % 67) + X * (C (p.coeff (n+67) % 67) + X *
    (C (p.coeff (n+134) % 67) + X * C (p.coeff (n+201) % 67)))

theorem slice_eval (p : ℕ[X]) (h : p.eval 1 ≤ 264) (x z t n : ℕ) :
    (slice (small p x z t) n).eval B = low n x z t (p.eval B) := by
  have he : (small p x z t).eval B =
      p.eval B * (1+66*B)^(x%67) * (1+B)^(z%67) * (64+B)^(z%67) * (65+B)^(t%67) := by
    simp only [small,eval_mul,eval_add,eval_pow,eval_one,eval_C,eval_X]
  simp only [low,← he,extract _ (small_bound p h x z t),slice,eval_add,eval_C,eval_X,eval_mul]

theorem slice_bound (p : ℕ[X]) (n : ℕ) : (slice p n).eval 1 ≤ 264 := by
  simp only [slice,eval_add,eval_mul,eval_X,eval_C,one_mul]
  omega

theorem slice_degree (p : ℕ[X]) (n : ℕ) : (slice p n).natDegree ≤ 3 := by
  unfold slice
  compute_degree

theorem slice_coeff (p : ℕ[X]) (h : p.natDegree ≤ 267) (n j : ℕ) :
    (slice p n).coeff j = p.coeff (n+67*j) % 67 := by
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [slice,coeff_X_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by have := slice_degree p n; omega : (slice p n).natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+67*j)]
    rfl

end UniformBeta.Numeric
