module

public import PoweredBeta.Reflection
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace PoweredBeta

open Finset BetaCommon

/-- The exponent obtained by taking m−1 derivatives of the term indexed by j. -/
def order {a : ℕ} (m : ℕ) (j : Fin a) : ℕ := a - j.val + (m-1)

/-- Partial-fraction coefficients after division by (m−1)! for odd m. -/
def derived {a n : ℕ} (m : ℕ) (c : Pole n → Fin a → ℚ) (i : Pole n) (j : Fin a) : ℚ :=
  ((order m j - 1).choose (m-1) : ℚ) * c i j

def valueAt {a n : ℕ} (m : ℕ) (c : Pole n → Fin a → ℚ) (t : ℚ) : ℚ :=
  ∑ i, ∑ j, derived m c i j / (t - polePoint i) ^ order m j

theorem order_bounds {a m : ℕ} (hm : 0 < m) (j : Fin a) :
    m ≤ order m j ∧ order m j ≤ a + m - 1 := by
  unfold order
  omega

theorem derived_odd_zero {m a n : ℕ} (hm : Odd m)
    (hn : Even n) {W : Polynomial ℚ} (hw : W.comp (Polynomial.C (-2*(n:ℚ)) - Polynomial.X) = Polynomial.C ((-1 : ℚ)^a) * W)
    {c : Pole n → Fin a → ℚ} (hc : Expands W c) (j : Fin a)
    (hj : Odd (order m j)) : ∑ i, (-1 : ℚ)^i.val * derived m c i j = 0 := by
  have h : Odd (a-j.val) := by
    unfold order at hj
    rw [Nat.odd_iff] at hm hj ⊢
    omega
  simp only [derived, mul_left_comm ((-1 : ℚ)^_), ← mul_sum,
    odd_cancel hn hc hw j h, mul_zero]

open PowerSeries in
/-- Expansion of a single inverse linear power at a regular point. -/
noncomputable def inverseBlock (x : ℚ) (d : ℕ) : PowerSeries ℚ :=
  C ((x^d)⁻¹) * rescale (-x⁻¹) (invOneSubPow ℚ d).val

open PowerSeries in
theorem inverseBlock_mul {x : ℚ} (hx : x ≠ 0) {d : ℕ} (hd : 0 < d) :
    inverseBlock x d * (X + C x)^d = 1 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := congrArg (rescale (-x⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one ℚ l)
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
  have hx' : (X + C x : PowerSeries ℚ) = C x * (1 - C (-x⁻¹) * X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hx, map_neg, map_one]
    ring
  rw [inverseBlock, hx', mul_pow, invOneSubPow_val_succ_eq_mk_add_choose, mul_mul_mul_comm,
    h, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hx), map_one, mul_one]

open PowerSeries in
theorem inverseBlock_coeff (x : ℚ) {d k : ℕ} (hd : 0 < d) (hk : Even k) :
    coeff k (inverseBlock x d) = ((d + k - 1).choose k : ℚ) / x^(d+k) := by
  rw [inverseBlock, coeff_C_mul, coeff_rescale, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hd,
    coeff_mk, Nat.choose_symm_add, show d - 1 + k = d + k - 1 by omega, hk.neg_pow,
    inv_pow, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

open Polynomial

/-- The Taylor homomorphism with values in the ring of formal power series. -/
noncomputable def atPoint (t : ℚ) : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom t).toRingHom

theorem atPoint_C (t x : ℚ) : atPoint t (C x) = PowerSeries.C x := by
  change (↑(taylor t (C x)) : PowerSeries ℚ) = _
  rw [taylor_C, coe_C]

theorem atPoint_linear (t x : ℚ) :
    atPoint t (X - C x) = PowerSeries.X + PowerSeries.C (t - x) := by
  rw [map_sub, atPoint_C, map_sub, ← add_sub_assoc]
  change (↑(taylor t X) : PowerSeries ℚ) - _ = _
  rw [taylor_X, Polynomial.coe_add, coe_C, coe_X]

theorem atPoint_constant (t : ℚ) (P : Polynomial ℚ) :
    PowerSeries.constantCoeff (atPoint t P) = P.eval t := by
  change PowerSeries.constantCoeff (↑(taylor t P) : PowerSeries ℚ) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_zero_eq_eval_zero,
    taylor_eval, zero_add]

noncomputable def denominator (a n : ℕ) : Polynomial ℚ :=
  ∏ i : Pole n, poleFactor polePoint a i

theorem denominator_eval_ne {a n : ℕ} {t : ℚ} (ht : ∀ i : Pole n, t ≠ polePoint i) :
    (denominator a n).eval t ≠ 0 := by
  rw [denominator, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [poleFactor, eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (ht i))

theorem expansion_series {a n : ℕ} {W : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands W c)
    {t : ℚ} (ht : ∀ i : Pole n, t ≠ polePoint i) :
    atPoint t (W) * (atPoint t (denominator a n))⁻¹ =
      ∑ i, ∑ j, PowerSeries.C (c i j) * inverseBlock (t - polePoint i) (a - j.val) := by
  let g := atPoint t
  let Q := denominator a n
  let L (i : Pole n) := X - C (polePoint i)
  have hu : PowerSeries.constantCoeff (g Q) ≠ 0 := by
    rw [show g = atPoint t from rfl, atPoint_constant]
    exact denominator_eval_ne ht
  have hf (i : Pole n) : Q = otherPoleFactors polePoint a i * L i ^ a := by
    rw [show Q = denominator a n from rfl, denominator]
    exact (prod_erase_mul _ _ (mem_univ i)).symm
  change g _ * (g Q)⁻¹ = _
  suffices H : g (W) =
      (∑ i, ∑ j, PowerSeries.C (c i j) * inverseBlock (t - polePoint i) (a - j.val)) * g Q by
    rw [H, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]
  rw [show W = _ from hc, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  have he : g Q = g (otherPoleFactors polePoint a i) * g (L i) ^ j.val *
      g (L i) ^ (a - j.val) := by
    rw [hf i, map_mul, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le]
  have hi : inverseBlock (t - polePoint i) (a - j.val) * g (L i) ^ (a - j.val) = 1 := by
    rw [show g (L i) = _ from atPoint_linear t (polePoint i)]
    exact inverseBlock_mul (sub_ne_zero.mpr (ht i)) (Nat.sub_pos_of_lt j.isLt)
  rw [he, smul_eq_C_mul, map_mul, show g (C (c i j)) = _ from atPoint_C t _, map_pow,
    mul_mul_mul_comm (PowerSeries.C _) _ _ _, hi, mul_one]
  dsimp only [L]
  ac_rfl

/-- Coefficient extraction gives the divided derivative. -/
theorem valueAt_eq_coeff {m a n : ℕ} (hm : Odd m) {W : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands W c)
    {t : ℚ} (ht : ∀ i : Pole n, t ≠ polePoint i) :
    valueAt m c t = PowerSeries.coeff (m-1)
      (atPoint t (W) * (atPoint t (denominator a n))⁻¹) := by
  have hk : Even (m-1) := by rw [Nat.odd_iff] at hm; rw [Nat.even_iff]; omega
  rw [expansion_series hc ht, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_C_mul, inverseBlock_coeff _ (Nat.sub_pos_of_lt j.isLt) hk,
    derived, order]
  ring


theorem valueAt_zero {m a n : ℕ} (hm : Odd m) {W : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands W c) {t : ℚ} (ht : ∀ i : Pole n, t ≠ polePoint i)
    (hz : (X - C t)^m ∣ W) : valueAt m c t = 0 := by
  obtain ⟨U, hU⟩ := hz
  rw [valueAt_eq_coeff hm hc ht, hU, map_mul (atPoint t), map_pow (atPoint t), atPoint_linear,
    sub_self, map_zero, add_zero, mul_assoc (PowerSeries.X ^ m), PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by have := hm.pos; omega)]

end PoweredBeta
