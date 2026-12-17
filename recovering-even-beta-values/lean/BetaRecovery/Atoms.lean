module

public import Mathlib
public import BetaRecovery.Recovery

@[expose] public section
noncomputable section
namespace BetaRecovery

open Filter Topology Finset Polynomial

theorem pole_deriv (i a : ℕ) :
    iteratedDeriv i (fun x : ℝ => (x + (a + 1/2 : ℝ))⁻¹) =
      fun x => (-1:ℝ)^i * pole i a x := by
  rw [iteratedDeriv_comp_add_const i Inv.inv]
  funext x
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
  have he : (-1 - (i:ℤ)) = -((i+1:ℕ):ℤ) := by omega
  rw [he, zpow_neg, zpow_natCast]
  simp only [pole, div_eq_mul_inv, mul_assoc]

theorem even_shift (i a h : ℕ) (x : ℝ) :
    iteratedDeriv (2*h) (pole i a) x = pole (i+2*h) a x := by
  have he := congrArg (fun f : ℝ → ℝ => iteratedDeriv (2*h) f x) (pole_deriv i a)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, Nat.add_comm (2*h),
    pole_deriv, pow_add, Even.neg_one_pow (even_two_mul h), mul_one] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : (-1:ℝ)^i ≠ 0) he.symm

theorem pole_smooth (i a k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ k (pole i a) x := by
  unfold pole
  exact contDiffAt_const.div ((contDiffAt_id.add contDiffAt_const).pow _) (by
    change (x + (a + 1/2 : ℝ))^(i+1) ≠ 0; positivity)

theorem layer_smooth (t : Table) (i k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ k (layer t i) x :=
  ContDiffAt.sum fun a _ => contDiffAt_const.mul (pole_smooth i a k hx)

end BetaRecovery
