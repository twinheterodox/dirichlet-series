module
public import MobiusGap.Split
@[expose] public section

/-! Multiplicative functions with prescribed values on prime powers. -/
noncomputable section
open Finset ArithmeticFunction
namespace MobiusGap

abbrev AF := ArithmeticFunction ℂ

def assemble (x : ℕ → ℕ → ℂ) : AF :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod x,by simp⟩

theorem assemble_value (x : ℕ → ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    assemble x n = n.factorization.prod x := ite_eq_right hn

theorem assemble_mult (x : ℕ → ℕ → ℂ) : (assemble x).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [assemble_value]
  · intro m n hm hn hc
    rw [assemble_value _ (mul_ne_zero hm hn),assemble_value _ hm,assemble_value _ hn,
      Nat.factorization_mul_of_coprime hc,← Finsupp.prod_add_index_of_disjoint]
    exact hc.disjoint_primeFactors

theorem assemble_pow (x : ℕ → ℕ → ℂ) {p : ℕ} (hp : p.Prime) (h : x p 0 = 1) (j : ℕ) :
    assemble x (p^j) = x p j := by
  rw [assemble_value _ (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,
    Finsupp.prod_single_index h]

theorem convolution_pow (ν g : AF) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (ν * g) (p^j) = ∑ i ∈ range (j+1), ν (p^(j-i)) * g (p^i) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y => ν x * g y),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

def input (P : Classifier) : AF :=
  assemble fun p j => if j = 0 then 1 else if P p ∧ j = 1 then -1 else 0

def output (P : Classifier) : AF := (ArithmeticFunction.zeta : AF) * input P

theorem input_mult (P : Classifier) : (input P).IsMultiplicative := assemble_mult _

theorem output_mult (P : Classifier) : (output P).IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (input_mult P)

theorem construction_pair (P : Classifier) : Pair (output P) (input P) :=
  fun _ _ => coe_zeta_mul_apply

theorem input_pow (P : Classifier) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    input P (p^j) = if j = 0 then 1 else if P p ∧ j = 1 then -1 else 0 := by
  unfold input
  rw [assemble_pow _ hp (by simp)]

theorem output_pow (P : Classifier) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    output P (p^j) = if j = 0 then 1 else if P p then 0 else 1 := by
  rw [output,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  induction j with
  | zero => simp [input_mult]
  | succ j ih =>
    rw [sum_range_succ,ih,input_pow P hp]
    cases j <;> cases P p <;> simp

end MobiusGap
