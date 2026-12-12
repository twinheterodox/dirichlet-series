module

public import AsymptoticBeta.Bound
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real

def E (n i : ℕ) : ℝ := (n.factorial:ℝ) ^ (i/n) * (i%n).factorial
def factor (n h s A : ℕ) : ℝ :=
  (A:ℝ)^n * (n.factorial:ℝ)^s / (n.factorial:ℝ)^h

theorem E_pos (n i : ℕ) : 0 < E n i := by unfold E; positivity

theorem factor_pos (n h s : ℕ) {A : ℕ} (ha : 0 < A) : 0 < factor n h s A := by
  unfold factor; positivity

theorem E_bound (n i : ℕ) : (n:ℝ)^i / E n i ≤ exp (i + (n:ℝ)) := by
  calc
    _ = ((n:ℝ)^n / n.factorial)^(i/n) * ((n:ℝ)^(i%n) / (i%n).factorial) := by
      rw [div_pow,← pow_mul, div_mul_div_comm, ← pow_add, Nat.div_add_mod]
      rfl
    _ ≤ (exp n)^(i/n) * exp n := by
      have hn : (0:ℝ) ≤ n := by positivity
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_div_factorial_le_exp n hn n) _)
        (pow_div_factorial_le_exp n hn _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
      gcongr
      exact_mod_cast Nat.div_mul_le_self i n

theorem lcm_bound (n s : ℕ) : (n.lcmUpto:ℝ)^s ≤ exp (8 * n * (s:ℝ)) := by
  have hp : (0:ℝ) < n.lcmUpto := by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,log_exp,
    ← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) (by positivity)
  have h' : log 4 + 4 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [mul_comm (s:ℝ)]
  gcongr
  exact h.trans (mul_le_mul_of_nonneg_right h' (by positivity))

theorem majorant_bound (n h s A : ℕ) {b : ℝ} (hb : 0 < b) :
    majorant n h s (factor n h s A) b ≤ (A:ℝ)^n * exp ((h:ℝ)*n) / b^s := by
  have hf : 0 ≤ factor n h s A := by unfold factor; positivity
  calc
    _ = (A:ℝ)^n * ((n:ℝ)^n / n.factorial)^h / b^s := by
      rw [majorant,abs_of_nonneg hf,factor,pow_mul,div_pow,mul_pow]
      field_simp
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      gcongr
      exact pow_div_factorial_le_exp n (by positivity) _

end AsymptoticBeta
