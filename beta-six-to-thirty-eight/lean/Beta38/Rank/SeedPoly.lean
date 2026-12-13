module

public import Beta38.Rank.IndepSeedTest

@[expose] public section
namespace Beta38.Rank.IN.SeedPoly
open Finset
variable {K : Type*} [Field K]

/-- Integer coefficients in ascending order. -/
abbrev Coeff := List ℤ

def add : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | x::xs, y::ys => (x+y)::add xs ys

def linear (a b : ℤ) (p : Coeff) : Coeff :=
  add (p.map (b * ·)) (0 :: p.map (a * ·))

def times (a b : ℤ) : ℕ → Coeff → Coeff
  | 0, p => p
  | n+1, p => linear a b (times a b n p)

def horner (a b : ℤ) (u : ℕ → ℤ) : ℕ → Coeff
  | 0 => []
  | n+1 => add [u n] (linear a b (horner a b u n))

def trim : Coeff → Coeff
  | [] => []
  | z::p => let t := trim p; if z=0 ∧ t=[] then [] else z::t

def val (x : K) : Coeff → K
  | [] => 0
  | z::p => z + x*val x p

theorem sum (x : K) (p q : Coeff) : val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons z p ih =>
    cases q with
    | nil => simp [add,val]
    | cons t q => simp only [add,val,ih,Int.cast_add];ring

theorem scale (x : K) (c : ℤ) (p : Coeff) : val x (p.map (c * ·)) = c*val x p := by
  induction p with
  | nil => simp [val]
  | cons z p ih => simp only [List.map_cons,val,Int.cast_mul,ih];ring

theorem lin (x : K) (a b : ℤ) (p : Coeff) :
    val x (linear a b p) = (a*x+b)*val x p := by
  simp only [linear,sum,scale,val,Int.cast_zero]
  ring

theorem power (x : K) (a b : ℤ) (n : ℕ) (p : Coeff) :
    val x (times a b n p) = (a*x+b)^n*val x p := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,lin,ih,pow_succ];ring

theorem coeffs (x : K) (a b : ℤ) (u : ℕ → ℤ) (n : ℕ) :
    val x (horner a b u n) = ∑ i ∈ range n, (u i : K)*(a*x+b)^(n-1-i) := by
  induction n with
  | zero => simp [horner,val]
  | succ n ih =>
    rw [horner,sum,lin,ih,sum_range_succ,Finset.mul_sum]
    simp only [val,mul_zero,add_zero,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n-i=n-1-i+1 by omega,pow_succ]
    ring

theorem trim_val (x : K) (p : Coeff) : val x (trim p) = val x p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    simp only [trim]
    split
    · next h => simp only [val,h.1,Int.cast_zero,← ih,h.2,mul_zero,add_zero]
    · simp [val,ih]

def left (k : ℕ) := times 2 1 (5+2*k) (times 2 (-1) 5 (times 2 3 5 [1]))

def right (u : ℕ → ℤ) :=
  add (times 1 1 34 (horner 1 0 u 34))
    (times 1 0 34 (horner 1 1 (fun i ↦ (-1)^i*u i) 34))

def read (v : Fin 34 → ℤ) (i : ℕ) := if h : i < 34 then v ⟨i,h⟩ else 0

def check (k : ℕ) (v : Fin 34 → ℤ) := trim (left k) = trim (right (read v))

variable [CharZero K]

theorem expand_left (x : K) (k : ℕ) :
    val (x-1/2) (left k) = 2^(15+2*k)* (x^5*(x^2-1)^5*(x^2)^k) := by
  simp only [left,power,val]
  push_cast
  rw [show (2:K)*(x-1/2)+1=2*x by ring,
    show (2:K)*(x-1/2)+ -1=2*(x-1) by ring,
    show (2:K)*(x-1/2)+3=2*(x+1) by ring,pow_add,pow_add]
  simp only [mul_pow,pow_mul]
  ring


theorem test (k : ℕ) (v : Fin 34 → ℤ) (h : check k v) :
    testG (K := K) 1 0 one34 (Polynomial.X ^ k) =
      Fseed (spOf (fun i ↦ (v i : K) / 2^(15+2*k))) := by
  apply testG_seed
  intro x
  have e := congrArg (val (x-1/2)) h
  rw [trim_val,trim_val,expand_left,right,sum,power,power,coeffs,coeffs] at e
  simp only [Int.cast_one,Int.cast_zero,one_mul,add_zero,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,show x-1/2+1=x+1/2 by ring,Finset.mul_sum,← sum_add_distrib] at e
  rw [Polynomial.eval_pow,Polynomial.eval_X]
  apply mul_left_cancel₀ (show (2:K)^(15+2*k) ≠ 0 by exact pow_ne_zero _ (by norm_num))
  rw [e,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [read,spOf,dite_eq_left hi']
  field_simp


end Beta38.Rank.IN.SeedPoly
