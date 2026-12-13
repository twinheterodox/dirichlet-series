module

public import Ordinary.Integrals

@[expose] public noncomputable section
namespace Ordinary
open Finset Polynomial Complex

theorem reproduce (n : ℕ) (f : ℚ[X]) (h : f.natDegree ≤ n) :
    ∑ m ∈ range (n+1), weight n m * f.eval (m:ℚ) = f.eval (1/4) := by
  have hi : Set.InjOn (fun j : ℕ => (j:ℚ)) (range (n+1) : Set ℕ) :=
    (Nat.cast_injective (R:=ℚ)).injOn
  have hd : f.degree < ↑(range (n+1)).card :=
    degree_le_natDegree.trans_lt (by rw [card_range];exact_mod_cast Nat.lt_succ_of_le h)
  have e := congrArg (Polynomial.eval (1/4)) (Lagrange.eq_interpolate hi hd)
  simpa only [weight,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm] using e.symm

theorem weights_sum (n : ℕ) : ∑ m ∈ range (n+1), weight n m = 1 := by
  simpa using reproduce n 1 (by simp)

theorem weights_complex (n : ℕ) : ∑ m ∈ range (n+1), (weight n m:ℂ) = 1 := by
  exact_mod_cast weights_sum n

theorem moments (n j : ℕ) (hj : j ≤ n) :
    ∑ m ∈ range (n+1), (weight n m:ℂ) * moment m j 1 = if j = 0 then 1 else 0 := by
  by_cases hz : j = 0
  · simpa [hz] using weights_complex n
  have he := reproduce n ((X - C (1/4))^j) (by simpa)
  simp only [eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow hz] at he
  have hc : ∑ m ∈ range (n+1), (weight n m:ℂ) * ((m:ℂ)-1/4)^j = 0 := by
    have he' := congrArg (fun q : ℚ => (q:ℂ)) he
    push_cast at he'
    exact he'
  rw [ite_eq_right hz]
  calc
    _ = (∑ m ∈ range (n+1), (weight n m:ℂ) * ((m:ℂ)-1/4)^j) *
        (tau^j / j.factorial) := by
      rw [sum_mul];apply sum_congr rfl
      intro m _
      simp only [moment,lift_one,turn,mul_pow]
      ring
    _ = 0 := by rw [hc,zero_mul]

theorem winding (n : ℕ) :
    (∑ m ∈ range (n+1), weight n m) = 1 ∧
    (∀ j, 0 < j → j ≤ n → average n (pureWord j) = 0) ∧
    average n (mixedWord n) = difference n := by
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨weights_sum n,fun j hp hj => ?_,?_⟩
  · simp only [average,pure_integral _ _ ht,moments n j hj,ite_eq_right hp.ne']
  have hsum : ∑ m ∈ range (n+1), (weight n m:ℂ) * correction m n 1 = polylog n (-1) := by
    simp only [correction,mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm (↑(weight n _):ℂ) (polylog _ _),← mul_sum]
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [weights_complex]
    intro j hj hn
    rw [moments n j (Nat.le_of_lt_succ (mem_range.mp hj)),ite_eq_right hn,mul_zero]
  simp only [average,mixed_integral _ _ ht,path_one,mul_sub,sum_sub_distrib,hsum,
    ← sum_mul,weights_complex,one_mul,difference]

theorem minimal (n : ℕ) (s : Finset ℤ) (a : ℤ → ℚ)
    (h : ∀ f : ℚ[X], f.natDegree ≤ n → ∑ m ∈ s, a m * f.eval (m:ℚ) = f.eval (1/4)) :
    n+1 ≤ s.card := by
  by_contra! hlt
  let f : ℚ[X] := ∏ m ∈ s, (X-C (m:ℚ))
  have hd : f.natDegree ≤ n := by
    unfold f
    rw [natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    exact Nat.le_of_lt_succ hlt
  have he := h f hd
  have he' : f.eval (1/4) = 0 := by
    rw [← he];apply sum_eq_zero
    intro m hm
    rw [show f.eval (m:ℚ) = 0 by
      unfold f;rw [eval_prod];exact prod_eq_zero hm (by simp),mul_zero]
  apply absurd he'
  unfold f
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro m _
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro eq
  have : (1:ℤ) = m * 4 := by exact_mod_cast (div_eq_iff (by norm_num : (4:ℚ) ≠ 0)).mp eq
  omega

end Ordinary
