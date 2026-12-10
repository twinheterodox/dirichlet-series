module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! Differentiation on the rational function field, used to differentiate
the polynomial rows while keeping track of their rational span. -/

namespace EvenBeta

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

local notation "P" => algebraMap K[X] (RatFunc K)

private noncomputable def fractionDerivative (p q : K[X]) : RatFunc K :=
  (P p.derivative * P q - P p * P q.derivative) / (P q) ^ 2

private theorem fractionDerivative_eq {p q u v : K[X]} (hq : q ≠ 0) (hv : v ≠ 0)
    (h : v * p = q * u) : fractionDerivative p q = fractionDerivative u v := by
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero hv
  have h₀ := congrArg P h
  have h₁ := congrArg (fun r : K[X] ↦ P r.derivative) h
  simp only [derivative_mul, map_mul, map_add] at h₀ h₁
  unfold fractionDerivative
  field_simp
  linear_combination P q * P v * h₁ - (P v * P q.derivative + P q * P v.derivative) * h₀

private noncomputable def rationalDiff (f : RatFunc K) : RatFunc K :=
  f.liftOn' fractionDerivative (fun {_ _ _} hq hv ↦
    fractionDerivative_eq (mul_ne_zero hv hq) hq (by ring))

private theorem rationalDiff_div (p q : K[X]) :
    rationalDiff (P p / P q) = fractionDerivative p q := by
  unfold rationalDiff
  apply RatFunc.liftOn'_div
  intro v
  simp [fractionDerivative]

private theorem rationalDiff_polynomial (p : K[X]) :
    rationalDiff (P p) = P p.derivative := by
  have h : P p = P p / P (1 : K[X]) := by simp
  conv_lhs => rw [h]
  rw [rationalDiff_div]
  simp [fractionDerivative]

private theorem rationalDiff_add (f g : RatFunc K) :
    rationalDiff (f + g) = rationalDiff f + rationalDiff g := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
    induction g using RatFunc.induction_on with
    | f u v hv =>
      have hq' := RatFunc.algebraMap_ne_zero hq
      have hv' := RatFunc.algebraMap_ne_zero hv
      have he : P p / P q + P u / P v = P (p * v + q * u) / P (q * v) := by
        rw [div_add_div _ _ hq' hv']
        simp only [map_add, map_mul]
      rw [he, rationalDiff_div, rationalDiff_div, rationalDiff_div]
      simp only [fractionDerivative, map_add, derivative_mul, map_mul]
      field_simp
      ring

private theorem rationalDiff_mul (f g : RatFunc K) :
    rationalDiff (f * g) = f * rationalDiff g + g * rationalDiff f := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
    induction g using RatFunc.induction_on with
    | f u v hv =>
      have hq' := RatFunc.algebraMap_ne_zero hq
      have hv' := RatFunc.algebraMap_ne_zero hv
      have he : (P p / P q) * (P u / P v) = P (p * u) / P (q * v) := by
        simp [div_mul_div_comm]
      rw [he, rationalDiff_div, rationalDiff_div, rationalDiff_div]
      simp only [fractionDerivative, derivative_mul, map_add, map_mul]
      field_simp
      ring

/-- Formal derivative with respect to the variable of a rational function. -/
@[no_expose] noncomputable def rationalDerivative (K : Type*) [Field K] :
    Derivation K (RatFunc K) (RatFunc K) where
  toLinearMap :=
    { toFun := rationalDiff
      map_add' := rationalDiff_add
      map_smul' := fun c f ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, rationalDiff_mul, RingHom.id_apply,
          RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
          rationalDiff_polynomial, derivative_C, map_zero, mul_zero, add_zero] }
  leibniz' f g := by
    change rationalDiff (f * g) = f • rationalDiff g + g • rationalDiff f
    simpa only [smul_eq_mul] using rationalDiff_mul f g
  map_one_eq_zero' := by
    change rationalDiff (1 : RatFunc K) = 0
    have h := rationalDiff_polynomial (1 : K[X])
    simpa only [map_one, derivative_one, map_zero] using h

@[simp]
theorem rationalDerivative_polynomial (p : K[X]) :
    rationalDerivative K (P p) = P p.derivative := rationalDiff_polynomial p

theorem rationalDerivative_fraction (p q : K[X]) :
    rationalDerivative K (P p / P q) =
      (P p.derivative * P q - P p * P q.derivative) / (P q)^2 := rationalDiff_div p q

private theorem rootMultiplicity_derivative_numerator [CharZero K] {p q : K[X]} {t : K}
    (hp : p.eval t ≠ 0) (hq : q ≠ 0) (ht : q.IsRoot t) :
    (p.derivative * q - p * q.derivative).rootMultiplicity t = q.rootMultiplicity t - 1 := by
  obtain ⟨u, hqu, hu⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq t
  let k := q.rootMultiplicity t - 1
  have hroot : k + 1 = q.rootMultiplicity t :=
    Nat.sub_add_cancel ((rootMultiplicity_pos hq).2 ht)
  rw [← hroot] at hqu
  have hu' : u.eval t ≠ 0 := mt dvd_iff_isRoot.mpr hu
  have hkc : ((k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  let v := (X - C t) * (p.derivative * u - p * u.derivative) - p * C (k + 1 : K) * u
  have hv' : v.eval t ≠ 0 := by
    simp only [v, eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hp (by exact_mod_cast Nat.succ_ne_zero k)) hu'
  have hv : v ≠ 0 := fun h ↦ hv' (by simp [h])
  have he : p.derivative * q - p * q.derivative = (X - C t) ^ k * v := by
    rw [hqu, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
    simp only [Nat.cast_succ, v]
    ring
  rw [he, mul_comm, rootMultiplicity_mul_X_sub_C_pow hv, rootMultiplicity_eq_zero hv', zero_add]

/-- A rational function with a simple pole and nonzero residue cannot
cancel the derivative of a rational function. -/
theorem rationalDerivative_add_fraction_ne_zero [CharZero K]
    (f : RatFunc K) {a b : K[X]} {t : K}
    (ha : a.rootMultiplicity t = 1) (hb : b.eval t ≠ 0) :
    rationalDerivative K f + P b / P a ≠ 0 := by
  intro h
  let p := f.num
  let q := f.denom
  have hq : q ≠ 0 := RatFunc.denom_ne_zero f
  have ha₀ : a ≠ 0 := by intro he; simp [he] at ha
  have hb₀ : b ≠ 0 := fun he ↦ hb (by simp [he])
  have hq' : P q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have ha' : P a ≠ 0 := RatFunc.algebraMap_ne_zero ha₀
  have he : rationalDerivative K f = rationalDerivative K (P p / P q) := by
    rw [show P p / P q = f from RatFunc.num_div_denom f]
  rw [he, rationalDerivative_fraction] at h
  have hcross : a * (p.derivative * q - p * q.derivative) = -(b * q ^ 2) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul, map_sub, map_neg, map_pow]
    field_simp at h
    linear_combination h
  have ht : a.eval t = 0 := (rootMultiplicity_pos ha₀).1 (by rw [ha]; decide)
  have hc : q.eval t = 0 := by
    have h := congrArg (fun z : K[X] ↦ z.eval t) hcross
    simp only [eval_mul, eval_sub, eval_neg, eval_pow, ht, zero_mul] at h
    have h' : b.eval t * q.eval t ^ 2 = 0 := neg_eq_zero.mp h.symm
    by_contra hq
    exact (mul_ne_zero hb (pow_ne_zero 2 hq)) h'
  have hp : p.eval t ≠ 0 := by
    have hcop : p.eval t ≠ 0 ∨ q.eval t ≠ 0 := by
      simpa [Polynomial.aeval_def] using
        Polynomial.aeval_ne_zero_of_isCoprime (RatFunc.isCoprime_num_denom f) t
    exact hcop.resolve_right (not_not_intro hc)
  have hx : p.derivative * q - p * q.derivative ≠ 0 := by
    intro hz
    rw [hz, mul_zero, eq_neg_iff_add_eq_zero, zero_add] at hcross
    exact (mul_ne_zero hb₀ (pow_ne_zero _ hq)) hcross
  have hc' : q.IsRoot t := hc
  have hqpos := (rootMultiplicity_pos hq).2 hc'
  have hm := congrArg (rootMultiplicity t) hcross
  have hneg : -(b * q ^ 2) = (-b) * (q * q) := by ring
  have hb' : (-b).rootMultiplicity t = 0 := rootMultiplicity_eq_zero
    (by simpa only [IsRoot, eval_neg, neg_eq_zero] using hb)
  rw [rootMultiplicity_mul (mul_ne_zero ha₀ hx), ha,
    rootMultiplicity_derivative_numerator hp hq hc', hneg,
    rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr hb₀) (mul_ne_zero hq hq)),
    hb',
    rootMultiplicity_mul (mul_ne_zero hq hq)] at hm
  omega

end EvenBeta
