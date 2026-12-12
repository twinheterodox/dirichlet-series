module

public import AsymptoticBeta.KernelShift
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

theorem block_reflect (n : ℕ) (z : ℝ) :
    block n (1-n-z) = (-1)^n * block n z := by
  unfold block
  rw [← prod_range_reflect (fun i : ℕ ↦ 1-(n:ℝ)-z+i) n,
    ← show ∏ _i ∈ range n, (-1:ℝ) = (-1)^n by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have h := mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  ring

theorem numerator_even {T : Finset ℚ} (hR : ∀ t ∈ T, 1-t ∈ T) (k : ℕ) (z : ℝ) :
    numerator T k (-z) = numerator T k z := by
  unfold numerator
  refine prod_bij' (fun t _ ↦ 1-t) (fun t _ ↦ 1-t) hR hR
    (fun _ _ ↦ sub_sub_cancel _ _) (fun _ _ ↦ sub_sub_cancel _ _) ?_
  intro t _
  have he : -z - k + (t:ℝ) = 1 - ((2*k:ℕ):ℝ) - (z - k + ((1-t:ℚ):ℝ)) := by
    push_cast
    ring
  rw [he, block_reflect, pow_mul, neg_one_sq, one_pow, one_mul]

theorem kernel_even {T : Finset ℚ} (hR : ∀ t ∈ T, 1-t ∈ T) {s : ℕ} (hs : Even s)
    (k : ℕ) (c z : ℝ) : kernel T s k c (-z) = kernel T s k c z := by
  have he : -z - k = 1 - ((2*k+1:ℕ):ℝ) - (z - k) := by
    push_cast
    ring
  unfold kernel
  rw [numerator_even hR, he, block_reflect, mul_pow, ← pow_mul,
    Nat.mul_comm (2*k+1) s, pow_mul, hs.neg_one_pow, one_pow, one_mul]

theorem block_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < block n x :=
  prod_pos fun j _ ↦ by positivity

theorem block_upper {n : ℕ} {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hu' : u ≤ 1) :
    block n (x + u) ≤ (x + n)^n := by
  calc
    _ ≤ ∏ _ ∈ range n, (x+n) := by
      refine prod_le_prod₀ (fun i _ ↦ by positivity) (fun i hi ↦ ?_)
      have h : (i:ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
      linarith
    _ = _ := by simp

theorem block_lower {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    x * (n.factorial:ℝ) * (1 + x/n)^n ≤ block (n+1) x := by
  rw [block, prod_range_succ', Nat.cast_zero, add_zero, mul_comm _ x, mul_assoc,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← show ∏ _ ∈ range n, (1 + x/n) = (1 + x/n)^n by simp, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ hx.le
  refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
  have h : (i:ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
  push_cast
  field_simp
  nlinarith

end AsymptoticBeta
