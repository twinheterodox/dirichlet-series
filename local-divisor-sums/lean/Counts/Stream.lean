module
public import Counts.Potential
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

namespace Prediction

def depth (H n : ℕ) := n / H + 1

theorem depth_bound {H : ℕ} (hH : 0 < H) (n : ℕ) : n+1 ≤ depth H n * H := by
  have h := Nat.mod_lt n hH
  have hh := Nat.div_add_mod n H
  rw [depth, add_mul, mul_comm (n/H), one_mul]
  omega

variable {H : ℕ} (hH : 0 < H)

private theorem depth_step (n : ℕ) :
    depth H (n+1) = depth H n ∨ depth H (n+1) = depth H n + 1 := by
  by_cases hh : 0 < H
  · have h₁ : n/H ≤ (n+1)/H := Nat.div_le_div_right (Nat.le_succ n)
    have h₂ : (n+1)/H < n/H+2 := by
      rw [Nat.div_lt_iff_lt_mul hh, show n/H+2 = depth H n+1 from rfl, add_mul, one_mul]
      exact lt_of_le_of_lt (depth_bound hh n) (by omega)
    unfold depth
    omega
  · simp [depth, show H = 0 by omega]

def stream (h : 0 < H) : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ 0
  | n+1 => Function.update (stream h n) n (choose_value h (depth_bound h n) (stream h n)).choose

def forecast (h : 0 < H) (i : ℕ) := stream h (i+1) i

theorem forecast_spec (i : ℕ) :
    forecast hH i < H ∧ extra H (depth H i) i (stream hH i) (forecast hH i) ≤
      total H (depth H i) i (stream hH i) / H := by
  rw [forecast, stream, Function.update_self]
  exact (choose_value hH (depth_bound hH i) (stream hH i)).choose_spec

theorem stream_agree (i n : ℕ) (hi : i < n) : stream hH n i = forecast hH i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [stream, Function.update_of_ne (by omega : i ≠ n), ih]

theorem total_stream (n : ℕ) :
    total H (depth H n) n (stream hH n) ≤ 2 ^ depth H n * (1 + (H:ℝ)⁻¹)^n := by
  induction n with
  | zero =>
    simp [depth, total, cost, hits]
  | succ n ih =>
    have he : total H (depth H n) (n+1) (stream hH (n+1)) ≤
        2 ^ depth H n * (1 + (H:ℝ)⁻¹)^(n+1) := by
      have hf : ∀ i < n, stream hH (n+1) i = stream hH n i :=
        fun i hi ↦ (stream_agree hH _ _ (by omega : i < n+1)).trans (stream_agree hH _ _ hi).symm
      rw [total_step _ _ hf, pow_succ, ← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+(H:ℝ)⁻¹))
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (forecast_spec hH n).2
    rcases depth_step (H := H) n with e | e
    · rw [e]; exact he
    · rw [e, pow_succ, mul_right_comm]
      exact (total_extend _ _ _ _).trans (mul_le_mul_of_nonneg_right he (by norm_num))

theorem total_power (n : ℕ) : total H (depth H n) n (stream hH n) ≤
    (2:ℝ)^(3 * depth H n) := by
  apply (total_stream hH n).trans
  have he : (1 + (H:ℝ)⁻¹)^n ≤ 4 ^ depth H n := by
    apply le_trans (pow_le_pow_right₀ (by simp : 1 ≤ 1+(H:ℝ)⁻¹)
      (Nat.le_of_succ_le (depth_bound hH n)))
    rw [mul_comm (depth H n), pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact Real.one_add_inv_pow_le_exp.trans (by linarith [Real.exp_one_lt_three])
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^depth H n)).trans
  rw [← mul_pow, pow_mul]
  norm_num

end Prediction
end Counts
