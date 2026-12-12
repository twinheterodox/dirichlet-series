module

public import AsymptoticBeta.Tails

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Filter Finset Polynomial

def block (n : ℕ) (z : ℝ) := ∏ i ∈ range n, (z + i)

def numerator (T : Finset ℚ) (k : ℕ) (z : ℝ) :=
  ∏ t ∈ T, block (2*k) (z - k + (t:ℝ))

def kernel (T : Finset ℚ) (s k : ℕ) (c z : ℝ) :=
  c * numerator T k z / block (2*k+1) (z-k) ^ s

def leftRec (T : Finset ℚ) (s k : ℕ) : ℝ[X] :=
  (X + C ((k:ℝ)+1)) ^ s * ∏ t ∈ T, (X + C ((t:ℝ)-k))

def rightRec (T : Finset ℚ) (s k : ℕ) : ℝ[X] :=
  (X - C (k:ℝ)) ^ s * ∏ t ∈ T, (X + C ((t:ℝ)+k))

theorem block_step (n : ℕ) (z : ℝ) :
    z * block n (z+1) = (z + n) * block n z := by
  have h := prod_range_succ' (fun i : ℕ ↦ z + i) n
  rw [prod_range_succ] at h
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,
    show ∀ t : ℝ, z + (t + 1) = z + 1 + t by intro; ring] at h
  exact (mul_comm ..).trans (h.symm.trans (mul_comm ..))

theorem numerator_step (T : Finset ℚ) (k : ℕ) (z : ℝ) :
    (∏ t ∈ T, (z + ((t:ℝ)-k))) * numerator T k (z+1) =
      (∏ t ∈ T, (z + ((t:ℝ)+k))) * numerator T k z := by
  unfold numerator
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [show z + ((t:ℝ)-k) = z-k+t by ring, show z+1-k+t = z-k+t+1 by ring, block_step]
  push_cast
  ring

theorem denominator_step (k : ℕ) (z : ℝ) :
    (z-k) * block (2*k+1) (z+1-k) = (z+((k:ℝ)+1)) * block (2*k+1) (z-k) := by
  rw [show z+1-k = z-k+1 by ring, block_step]
  push_cast
  ring

theorem kernel_step (T : Finset ℚ) (s k : ℕ) (c z : ℝ)
    (h : block (2*k+1) (z-k) ≠ 0) (h' : block (2*k+1) (z+1-k) ≠ 0) :
    (leftRec T s k).eval z * kernel T s k c (z+1) =
    (rightRec T s k).eval z * kernel T s k c z := by
  simp only [leftRec,rightRec,kernel,eval_mul,eval_pow,eval_prod,eval_add,eval_X,eval_C,eval_sub]
  have hd := congrArg (fun a : ℝ ↦ a ^ s) (denominator_step k z)
  rw [mul_pow,mul_pow] at hd
  rw [← mul_div_assoc,← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ h') (pow_ne_zero _ h)]
  calc
    _ = c * ((∏ t ∈ T, (z + ((t:ℝ)-k))) * numerator T k (z+1)) *
        ((z+((k:ℝ)+1)) ^ s * block (2*k+1) (z-k)^s) := by ring
    _ = _ := by rw [numerator_step,← hd];ring

theorem block_atom {T : Finset ℚ} (hT : ∀ t ∈ T, 0 < t ∧ t < 1)
    (i : Atom T) (k n : ℕ) : block n (atom i-k) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have ht : 0 < (i.1.val:ℝ) ∧ (i.1.val:ℝ) < 1 := by exact_mod_cast hT _ i.1.property
  unfold atom
  intro h
  have h₁ : i.2 + j < (k:ℤ) := by exact_mod_cast (show (i.2:ℝ) + j < k by linarith)
  have h₂ : (k:ℤ) < i.2 + j + 1 := by exact_mod_cast (show (k:ℝ) < i.2 + j + 1 by linarith)
  omega

end AsymptoticBeta
