module

public import AsymptoticBeta.Vanishing
public import AsymptoticBeta.DetBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real Matrix

theorem gain_product {h n m : ℕ} (hh : 0 < h) (hn : 0 < n)
    {C H : ℝ} (hC : 0 < C) (hH : 64*(1+(h:ℝ)) ≤ H) (hm : C*n ≤ 2*(m:ℝ)) :
    (C/H)^m ≤ ∏ i : Fin m, gain h n i.val := by
  have hH' : 0 < H := by linarith
  have hd : (0:ℝ) < 2*h*n := by positivity
  have hp : (∏ i : Fin m, gain h n i.val) = (m.factorial : ℝ) / (2*h*n)^m := by
    rw [Fin.prod_univ_eq_prod_range (gain h n) m]
    simp only [gain,prod_div_distrib,prod_const,card_range]
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  have he : C/H * (2*h*n) ≤ m / exp 1 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hH' (by positivity)]
    calc
      _ = C*n*(2*h*exp 1) := by ring
      _ ≤ 2*(m:ℝ)*(2*h*3) := by gcongr; exact exp_one_lt_three.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) m)]
  rw [hp,le_div_iff₀ (by positivity),← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) he m).trans
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp m (by positivity) m)

theorem small_det {h n m e : ℕ} (hh : 0 < h) (hn : 0 < n) (hm' : 0 < m)
    {C H U : ℝ} (hC : 0 < C) (hH : 64*(1+(h:ℝ)) ≤ H) (hm : C*n ≤ 2*(m:ℝ))
    (hu : 0 ≤ U) (hlt : m * U < (C/H)^e)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (he : ∀ i j, |M i j| * (gain h n i.val)^e ≤ U) : |M.det| < 1 := by
  have hH' : 0 < H := by linarith
  have hh' := gain_product hh hn hC hH hm
  have hp : 0 < ∏ i : Fin m, gain h n i.val := lt_of_lt_of_le (by positivity) hh'
  rw [← mul_lt_mul_iff_left₀ (pow_pos hp e), one_mul]
  apply (det_bound M (fun i ↦ gain h n i.val) (by intro i; unfold gain; positivity) e he).trans_lt
  calc
    _ ≤ (m:ℝ)^m * U^m := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow m) (by positivity)
    _ < ((C/H)^e)^m := by rw [← mul_pow]; exact pow_lt_pow_left₀ hlt (by positivity) hm'.ne'
    _ = ((C/H)^m)^e := by rw [← pow_mul,mul_comm e m,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hh' _

end AsymptoticBeta
