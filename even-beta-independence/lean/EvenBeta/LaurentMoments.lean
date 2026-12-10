module

public import EvenBeta.Laurent
public import Mathlib.RingTheory.PowerSeries.Log

@[expose] public section

/-! The exact zero conditions on the Laurent coefficients are transported
to the coefficients of a logarithmic power series at 1. In that coordinate,
the polynomial parts have binomial coefficients and the logarithms have
denominators dividing powers of an ordinary LCM. -/

namespace EvenBeta

open PowerSeries

/-- Contribution of the pole `(i,j)` to the logarithmic series, in the
variable `X = z - 1`. -/
noncomputable def logarithmicTerm (i j : ℕ) : PowerSeries ℚ :=
  C ((i.factorial : ℚ)⁻¹) * (-log ℚ) ^ i * (1 + X) ^ j

noncomputable def logarithmicMoments {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) :
    PowerSeries ℚ :=
  ∑ ij, C (c ij : ℚ) * logarithmicTerm ij.1 ij.2

private noncomputable def atExp : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom (HasSubst.exp_sub_one (A := ℚ))

private theorem atExp_apply (f : PowerSeries ℚ) :
    atExp f = f.subst (exp ℚ - 1) := by
  unfold atExp
  rw [coe_substAlgHom]

private theorem atExp_logarithmicTerm (i j : ℕ) :
    atExp (logarithmicTerm i j) =
      C (((-1 : ℚ) ^ i) / (i.factorial : ℚ)) * (X ^ i * rescale (j : ℚ) (exp ℚ)) := by
  unfold logarithmicTerm
  have hC (q : ℚ) : atExp (C q) = C q := by
    rw [atExp_apply, subst_C]
    rfl
  have hlog : atExp (log ℚ) = X := by rw [atExp_apply, subst_log_exp_sub_one]
  have hX : atExp (X : PowerSeries ℚ) = exp ℚ - 1 := by
    rw [atExp_apply, subst_X HasSubst.exp_sub_one]
  simp only [map_mul, map_pow, map_neg, map_add, map_one, hC, hlog, hX,
    add_sub_cancel, exp_pow_eq_rescale_exp]
  rw [show -(X : PowerSeries ℚ) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul, mul_assoc]
  rw [div_eq_mul_inv, mul_comm ((-1 : ℚ) ^ i)]

private theorem coeff_atExp_logarithmicTerm (ν i j : ℕ) :
    coeff ν (atExp (logarithmicTerm i j)) =
      ((-1 : ℚ) ^ ν / (ν.factorial : ℚ)) * (laurentEntry ν i j : ℚ) := by
  rw [atExp_logarithmicTerm, coeff_C_mul, coeff_X_pow_mul']
  by_cases hi : i ≤ ν
  · rw [ite_eq_left hi, laurentEntry, ite_eq_left hi, coeff_rescale, coeff_exp]
    push_cast
    simp only [Algebra.algebraMap_self_apply]
    have hfac₁ : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have hfac₂ : ((ν - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (ν - i).factorial_ne_zero
    have hfac₃ : (ν.factorial : ℚ) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
    have hfac : (ν.choose i : ℚ) * i.factorial * (ν - i).factorial = ν.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have hchoose : 1 / (i.factorial : ℚ) * (1 / ((ν - i).factorial : ℚ)) =
        (ν.choose i : ℚ) / (ν.factorial : ℚ) := by
      field_simp
      linear_combination -hfac
    have hsign : (-1 : ℚ) ^ ν * (-(j : ℚ)) ^ (ν - i) =
        (-1 : ℚ) ^ i * (j : ℚ) ^ (ν - i) := by
      calc
        _ = (-1 : ℚ) ^ i * ((-1 : ℚ) ^ (ν - i) * (-(j : ℚ)) ^ (ν - i)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
        _ = _ := by rw [← mul_pow, neg_one_mul, neg_neg]
    calc
      _ = ((-1 : ℚ) ^ i * (j : ℚ) ^ (ν - i)) *
          (1 / (i.factorial : ℚ) * (1 / ((ν - i).factorial : ℚ))) := by ring
      _ = _ := by rw [hchoose, ← hsign]; ring
  · rw [ite_eq_right hi, laurentEntry, ite_eq_right hi]
    simp

theorem coeff_logarithmicMoments_at_exp {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (ν : ℕ) :
    coeff ν ((logarithmicMoments c).subst (exp ℚ - 1)) =
      ((-1 : ℚ) ^ ν / (ν.factorial : ℚ)) * (laurentCoeff c ν : ℚ) := by
  rw [← atExp_apply]
  have hC (q : ℚ) : atExp (C q) = C q := by
    rw [atExp_apply, subst_C]
    rfl
  simp only [logarithmicMoments, map_sum, map_mul, hC, coeff_C_mul,
    coeff_atExp_logarithmicTerm, laurentCoeff, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- Killing the first logarithmic coefficients kills the same number of
Laurent coefficients at infinity. -/
theorem laurent_vanishing_of_moments {a n m : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (h : ∀ ν < m, coeff ν (logarithmicMoments c) = 0) :
    ∀ ν < m, laurentCoeff c ν = 0 := by
  have hm : (m : ℕ∞) ≤ (logarithmicMoments c).order := nat_le_order_iff.2 h
  have hs : (logarithmicMoments c).order ≤
      PowerSeries.order ((logarithmicMoments c).subst (exp ℚ - 1)) :=
    le_order_subst_left' (f := exp ℚ - 1) (φ := logarithmicMoments c) (by simp)
  intro ν hν
  have hν' : (ν : ℕ∞) < (m : ℕ∞) := by exact_mod_cast hν
  have hz := coeff_of_lt_order ν (hν'.trans_le (hm.trans hs))
  rw [coeff_logarithmicMoments_at_exp, mul_eq_zero] at hz
  have hf : (ν.factorial : ℚ) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have hg : ((-1 : ℚ) ^ ν / (ν.factorial : ℚ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by decide)) hf
  exact_mod_cast hz.resolve_left hg

/-- Exact Laurent vanishing gives the same vanishing order of the
logarithmic moment series at the point 1. -/
theorem moments_vanishing_of_laurent {a n m : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (h : ∀ ν < m, laurentCoeff c ν = 0) :
    ∀ ν < m, coeff ν (logarithmicMoments c) = 0 := by
  let f := logarithmicMoments c
  let g := f.subst (exp ℚ - 1)
  have hg : (m : ℕ∞) ≤ PowerSeries.order g := by
    apply nat_le_order_iff.mpr
    intro ν hν
    rw [show g = (logarithmicMoments c).subst (exp ℚ - 1) from rfl,
      coeff_logarithmicMoments_at_exp, h ν hν, Int.cast_zero, mul_zero]
  have hcomp : PowerSeries.subst (log ℚ) g = f := by
    have he := congrFun (subst_comp_subst (R := ℚ) (a := exp ℚ - 1) (b := log ℚ)
      HasSubst.exp_sub_one HasSubst.log) f
    rw [show PowerSeries.subst (log ℚ) g = f.subst ((exp ℚ - 1).subst (log ℚ)) from he,
      subst_sub HasSubst.log, subst_exp_log, ← coe_substAlgHom HasSubst.log (R := ℚ),
      map_one, add_sub_cancel_left, X_subst]
  have hle : PowerSeries.order g ≤ PowerSeries.order f := by
    rw [← hcomp]
    exact le_order_subst_left' (f := log ℚ) (φ := g) constantCoeff_log
  exact nat_le_order_iff.mp (hg.trans hle)

end EvenBeta
