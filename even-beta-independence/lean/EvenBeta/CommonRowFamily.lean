module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

@[expose] public section

/-! Encode the solution families from Section 6 in a power series in a
second variable. Pascal's identity gives the derivative link for the
shifted family. The exponential of the auxiliary logarithm cancels the
extra term, leaving a single triangular system for every coefficient of
the second variable. -/

namespace EvenBeta

open PowerSeries

variable {E : Type*} [CommRing E] [Algebra ℚ E]

/-- Differentiate the coefficients with respect to the original variable,
leaving the auxiliary variable fixed. -/
noncomputable def coefficientDerivative (D : Derivation ℚ E E) (f : PowerSeries E) : PowerSeries E :=
  mk fun k ↦ D (coeff k f)

@[simp] theorem coeff_coefficientDerivative (D : Derivation ℚ E E) (f : PowerSeries E) (k : ℕ) :
    coeff k (coefficientDerivative D f) = D (coeff k f) := coeff_mk _ _

theorem coefficientDerivative_mul (D : Derivation ℚ E E) (f g : PowerSeries E) :
    coefficientDerivative D (f * g) =
      coefficientDerivative D f * g + f * coefficientDerivative D g := by
  ext k
  simp only [coeff_coefficientDerivative, coeff_mul, map_add, map_sum, D.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- The coefficient of degree `p` in the auxiliary series for component
`j+1` is the term with shift `p`, before multiplying by the exponential. -/
def shiftedFamily (g : ℕ → E) (j : ℕ) : PowerSeries E :=
  mk fun p ↦ (-1 : E) ^ p * ((j + p).choose p : E) * g (j + p + 1)

omit [Algebra ℚ E] in
@[simp] theorem coeff_shiftedFamily (g : ℕ → E) (j p : ℕ) :
    coeff p (shiftedFamily g j) = (-1 : E) ^ p * ((j + p).choose p : E) * g (j + p + 1) :=
  coeff_mk _ _

private theorem apply_derivation_to_signed_coeff (D : Derivation ℚ E E) (x : E) (p c : ℕ) :
    D ((-1 : E) ^ p * (c : E) * x) = (-1 : E) ^ p * (c : E) * D x := by
  simp [D.leibniz, smul_eq_mul, D.leibniz_pow, map_neg, D.map_one_eq_zero, D.map_natCast]

theorem coefficientDerivative_shiftedFamily_succ (D : Derivation ℚ E E)
    (α β : E) (g : ℕ → E) (hg : ∀ j, D (g (j + 2)) = α * g (j + 1) + β * g (j + 2))
    (j : ℕ) :
    coefficientDerivative D (shiftedFamily g (j + 1)) =
      C α * shiftedFamily g j + C β * shiftedFamily g (j + 1) -
        X * (C α * shiftedFamily g (j + 1)) := by
  ext p
  simp only [coeff_coefficientDerivative, coeff_shiftedFamily, apply_derivation_to_signed_coeff,
    map_sub, map_add, coeff_C_mul]
  have hp : j + 1 + p + 1 = j + p + 2 := by omega
  rw [hp, hg (j + p)]
  cases p with
  | zero => simp
  | succ p =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_shiftedFamily, pow_succ,
      show j + 1 + (p + 1) = j + p + 1 + 1 by omega, Nat.choose_succ_succ']
    push_cast
    simp only [show j + 1 + p = j + p + 1 by omega,
      show j + (p + 1) = j + p + 1 by omega]
    ring

theorem coefficientDerivative_shiftedFamily_zero (D : Derivation ℚ E E)
    (α β γ : E) (g : ℕ → E) (h₁ : D (g 1) = γ + β * g 1)
    (hg : ∀ j, D (g (j + 2)) = α * g (j + 1) + β * g (j + 2)) :
    coefficientDerivative D (shiftedFamily g 0) =
      C γ + C β * shiftedFamily g 0 - X * (C α * shiftedFamily g 0) := by
  ext p
  simp only [coeff_coefficientDerivative, coeff_shiftedFamily, Nat.zero_add, Nat.choose_self,
    Nat.cast_one, mul_one, map_sub, map_add, coeff_C_mul]
  cases p with
  | zero => simp [h₁]
  | succ p =>
    simp only [D.leibniz, D.leibniz_pow, map_neg, D.map_one_eq_zero, smul_eq_mul]
    rw [show (p.succ + 1) = p + 2 from rfl, hg p,
      coeff_succ_X_mul, coeff_C_mul, coeff_shiftedFamily, coeff_C]
    simp only [Nat.succ_ne_zero, ite_false, zero_add, Nat.choose_self,
      Nat.cast_one, mul_one, pow_succ]
    ring

/-- The auxiliary exponential with coefficients `L^q/q!`. -/
noncomputable def familyExp (L : E) : PowerSeries E := rescale L (exp E)

theorem coefficientDerivative_familyExp (D : Derivation ℚ E E) (L : E) :
    coefficientDerivative D (familyExp L) = X * (C (D L) * familyExp L) := by
  ext k
  rw [coeff_coefficientDerivative, familyExp, coeff_rescale, coeff_exp]
  rw [D.leibniz, D.map_algebraMap, smul_zero, zero_add, D.leibniz_pow]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_rescale, coeff_exp,
      Nat.add_sub_cancel, Nat.factorial_succ]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_succ,
      one_div, mul_inv_rev]
    have hc : ((k : E) + 1) * (algebraMap ℚ E) ((↑k + 1 : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ E) k, ← map_one (algebraMap ℚ E), ← map_add, ← map_mul,
        mul_inv_cancel₀ (by positivity : (k : ℚ) + 1 ≠ 0), map_one]
    rw [map_mul]
    calc
      _ = (((k : E) + 1) * (algebraMap ℚ E) ((↑k + 1 : ℚ)⁻¹)) *
          ((D L) * L ^ k * (algebraMap ℚ E) ((k.factorial : ℚ)⁻¹)) := by ring
      _ = _ := by rw [hc, one_mul, mul_assoc]

/-- Multiplying the shifted components by the exponential cancels the
extra logarithmic term, so one system governs every coefficient. -/
theorem coefficientDerivative_commonFamily_succ (D : Derivation ℚ E E)
    (L β : E) (g : ℕ → E)
    (hg : ∀ j, D (g (j + 2)) = D L * g (j + 1) + β * g (j + 2)) (j : ℕ) :
    coefficientDerivative D (familyExp L * shiftedFamily g (j + 1)) =
      C (D L) * (familyExp L * shiftedFamily g j) +
        C β * (familyExp L * shiftedFamily g (j + 1)) := by
  rw [coefficientDerivative_mul, coefficientDerivative_familyExp,
    coefficientDerivative_shiftedFamily_succ D (D L) β g hg]
  ring

theorem coefficientDerivative_commonFamily_zero (D : Derivation ℚ E E)
    (L β γ : E) (g : ℕ → E) (h₁ : D (g 1) = γ + β * g 1)
    (hg : ∀ j, D (g (j + 2)) = D L * g (j + 1) + β * g (j + 2)) :
    coefficientDerivative D (familyExp L * shiftedFamily g 0) =
      C γ * familyExp L + C β * (familyExp L * shiftedFamily g 0) := by
  rw [coefficientDerivative_mul, coefficientDerivative_familyExp,
    coefficientDerivative_shiftedFamily_zero D (D L) β γ g h₁ hg]
  ring

end EvenBeta
