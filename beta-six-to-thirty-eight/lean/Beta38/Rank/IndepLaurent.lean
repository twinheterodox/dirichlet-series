module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepLaurent.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonLaurent
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38
open scoped LaurentSeries PowerSeries RatFunc

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false
set_option linter.deprecated false

abbrev rf (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

theorem ratShift_add (a b : K) (f : RatFunc K) :
    ratShift a (ratShift b f) = ratShift (a + b) f := by
  induction f using RatFunc.induction_on' with
  | _pq p q hq => simp only [RatFunc.mk_eq_div, ratShift_fraction, Polynomial.taylor_taylor]

theorem ratShift_zero (f : RatFunc K) : ratShift 0 f = f := by
  induction f using RatFunc.induction_on' with
  | _pq p q hq => simp only [RatFunc.mk_eq_div, ratShift_fraction, Polynomial.taylor_zero]

theorem coeffAt_shift (a b : K) (j : ℤ) (f : RatFunc K) :
    coeffAt a j (ratShift b f) = coeffAt (a + b) j f := by
  change (algebraMap (RatFunc K) K⸨X⸩ (ratShift a (ratShift b f))).coeff j = _
  rw [ratShift_add]
  rfl

theorem laurentAt_polynomial (a : K) (p : K[X]) :
    laurentAt a (rf p) = (((p.taylor a : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (algebraMap K[X] (RatFunc K) p)) = _
  rw [ratShift_polynomial]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  rfl

theorem coeffAt_polynomial (a : K) (p : K[X]) (h : ℕ) :
    coeffAt a h (rf p) = (p.taylor a).coeff h := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_polynomial, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

theorem coeffAt_polynomial_neg (a : K) (p : K[X]) (j : ℤ) (hj : j < 0) :
    coeffAt a j (rf p) = 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_polynomial, PowerSeries.coeff_coe, ite_eq_left hj]

theorem powerSeries_inv_coe (f : K⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = (f : K⸨X⸩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← PowerSeries.coe_mul, PowerSeries.inv_mul_cancel f hf, PowerSeries.coe_one]

theorem laurentAt_regular (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) :
    laurentAt a (rf p / rf q) =
      (((((p.taylor a : K[X]) : K⟦X⟧) * (((q.taylor a : K[X]) : K⟦X⟧)⁻¹)) : K⟦X⟧) : K⸨X⸩) := by
  rw [map_div₀, laurentAt_polynomial, laurentAt_polynomial, PowerSeries.coe_mul,
    powerSeries_inv_coe]
  · rfl
  · simpa [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero] using hq

theorem coeffAt_regular_neg (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) (j : ℤ) (hj : j < 0) :
    coeffAt a j (rf p / rf q) = 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_regular a p q hq, PowerSeries.coeff_coe, ite_eq_left hj]

theorem coeffAt_boundary_factor (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) (r h : ℕ) (hh : h < r) :
    coeffAt a h (rf ((X - C a) ^ r * p) / rf q) = 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_regular a _ q hq, LaurentSeries.coeff_coe_powerSeries]
  simp only [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub,
    Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

def pole (a : K) (k : ℕ) : RatFunc K := (rf (X - C a))⁻¹ ^ k

theorem pole_fraction (a : K) (k : ℕ) : pole a k = rf 1 / rf ((X - C a) ^ k) := by
  simp [pole, rf, div_eq_mul_inv, inv_pow]

theorem pole_shift (a t : K) (k : ℕ) : ratShift t (pole a k) = pole (a - t) k := by
  rw [pole_fraction, ratShift_fraction, pole_fraction]
  simp only [Polynomial.taylor_one, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
    Polynomial.taylor_C]
  congr 3
  ring

theorem laurentAt_pole_self (a : K) (k : ℕ) :
    laurentAt a (pole a k) = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (pole a k)) = _
  rw [pole_shift, sub_self]
  simp only [pole, rf, map_zero, sub_zero, map_pow, map_inv₀, RatFunc.algebraMap_X,
    RatFunc.coe_X, HahnSeries.inv_single, inv_one]
  simp

theorem coeffAt_pole_self (a : K) (k : ℕ) (j : ℤ) :
    coeffAt a j (pole a k) = if j = -(k : ℤ) then 1 else 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_pole_self, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem coeffAt_pole_other_neg (a t : K) (k : ℕ) (hat : t ≠ a) (j : ℤ) (hj : j < 0) :
    coeffAt t j (pole a k) = 0 := by
  rw [pole_fraction]
  apply coeffAt_regular_neg t 1 ((X - C a) ^ k) _ j hj
  simpa using pow_ne_zero k (sub_ne_zero.mpr hat)

open Classical in

theorem coeffAt_pole_neg (a t : K) (k l : ℕ) (hl : 0 < l) :
    coeffAt t (-(l : ℤ)) (pole a k) = if t = a ∧ l = k then 1 else 0 := by
  by_cases hta : t = a
  · subst hta
    rw [coeffAt_pole_self]
    simp
  · rw [coeffAt_pole_other_neg a t k hta _ (by omega)]
    simp [hta]

theorem coeffAt_pole_four_mul (a m : K) (k : ℕ) (hma : m ≠ a) :
    coeffAt m 4 (pole a k) * (m - a) ^ (k + 4) = ((k + 3).choose 4 : K) := by
  cases k with
  | zero =>
    simp [pole,coeffAt,laurentAt]
  | succ k =>
    change coeffAt m ((4 : ℕ) : ℤ) (PE.pole a (k+1)) * (m-a)^(k+1+4) = _
    have e := PE.coeffAt_pole_regular a m hma k 4
    rw [e,show k+1+4=k+4+1 by omega,show k+1+3=k+4 by omega,
      div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hma))]
    norm_num

end Beta38.Rank.IN
