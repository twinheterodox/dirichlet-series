module

public import FifteenBeta.Coordinates
public import PoweredBeta.Bridge
public import FifteenBeta.PowerBounds

@[expose] public section
noncomputable section
namespace FifteenBeta
open Finset BetaIrr BetaIrr.Fifteen BetaCommon PowerSeries
open PoweredBeta (Pole denominator other_ne den_local atPoint polePoint local_series change_origin)
variable {q : ℕ}

theorem den_power (n q : ℕ) : denominator 31 n ^ q = denominator (31*q) n := by
  simp only [denominator, poleFactor, ← prod_pow, pow_mul]

theorem cross_power (m q : ℕ) (k : Pole (nOf m)) :
    C ((2:ℚ)^(H m*q)) * rescale 2 (atPoint (polePoint k) (numerator (m+1) 1 ^ q)) *
        PF.shiftPS (cen k.val) (Dpoly m) ^ q =
    PF.shiftPS (cen k.val) (Npoly m) ^ q *
        rescale 2 (atPoint (polePoint k) (denominator (31*q) (nOf m))) := by
  rw [← change_origin, ← change_origin, ← den_power, map_pow, map_pow, map_pow, map_pow,
    map_pow, map_ofNat, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
  simpa only [map_mul, map_pow, map_ofNat, I3.cen, cen] using
    congrArg (fun a ↦ PF.shiftPS (cen k.val) a ^ q) (cross m)

private theorem cancel_cross {a f b d v : PowerSeries ℚ} {i s : ℕ}
    (hb : b ≠ 0) (hd : d ≠ 0) (hi : i ≤ s)
    (h : a * (v * b) * (X^i * d) = f * d * ((C 2 * X)^s * b)) :
    a * v = C (2^s) * (X^(s-i) * f) := by
  apply mul_right_cancel₀ (show b * (X^i * d) ≠ 0 from
    mul_ne_zero hb (mul_ne_zero (pow_ne_zero i X_ne_zero) hd))
  rw [mul_assoc a, ← mul_assoc v, ← mul_assoc a, h, mul_pow, map_pow]
  calc
    _ = C 2 ^ s * ((X ^ s) * f) * (b * d) := by ring
    _ = _ := by rw [show X ^ s = (X:PowerSeries ℚ)^(s-i)*X^i by
                        rw [← pow_add, Nat.sub_add_cancel hi]]; ring

set_option maxHeartbeats 800000 in
theorem coefficient_series (m : ℕ) (hq : 0 < q) (k : Pole (nOf m)) :
    ∃ F : PowerSeries ℚ, (∀ j : Fin (31*q), coeff j.val F = poles hq (m+1) k j) ∧
    C ((2:ℚ)^(H m*q)) * rescale 2 F =
      C (2^(31*q)) * (X^(31*q - q*Bk m k.val) * fSeries m k.val ^ q) := by
  obtain ⟨F,hF,hv⟩ := local_series (n := nOf m) (c := poles hq (m+1)) (expansion_exists (d := m+1) hq (le_refl 1)).choose_spec k
  refine ⟨F,hF,?_⟩
  let t := PF.shiftPS (cen k.val)
  let d := t (PF.cof (range (nOf m + 1)) cen (Bk m) k.val)
  have hd : denSeries m k.val * d = 1 := denSeries_mul m k.val
  have hD : t (Dpoly m)^q = X^(q*Bk m k.val) * d^q := by
    have hk : k.val ∈ range (nOf m+1) := mem_range.mpr k.isLt
    rw [Dpoly, PF.den_eq _ _ _ hk, map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (Bk m k.val)]
    simp only [t, d, PF.shiftPS_X_sub_C, sub_self, map_zero, zero_add]
  have hN : t (Npoly m)^q = fSeries m k.val ^ q * d^q := by
    rw [← mul_pow, fSeries_eq, mul_assoc, hd, mul_one]
  apply cancel_cross (other_ne k (31*q)) (pow_ne_zero q (right_ne_zero_of_mul_eq_one hd))
    (by rw [mul_comm q]; exact Nat.mul_le_mul_right _ (Bk_le m k.val))
  have hc := cross_power m q k
  change _ * _ * t (Dpoly m)^q = t (Npoly m)^q * _ at hc
  rw [hD, hN, den_local] at hc
  rw [← map_mul]
  rw [hv]
  exact hc

/-- Each change of pole order contributes its own power of two. -/
theorem coefficient_bridge (m : ℕ) (hq : 0 < q) (k : Pole (nOf m)) (j : Fin (31*q)) :
    2^(H m*q) * poles hq (m+1) k j =
      2^(31*q-j.val) * aPow m q (31*q-j.val) k.val := by
  obtain ⟨F,hF,h⟩ := coefficient_series m hq k
  have he := congrArg (coeff j.val) h
  rw [coeff_C_mul, coeff_rescale, hF, coeff_C_mul, coeff_X_pow_mul'] at he
  have hj := j.isLt
  have hb : q*Bk m k.val ≤ 31*q := by
    rw [mul_comm q]; exact Nat.mul_le_mul_right _ (Bk_le m k.val)
  apply mul_left_cancel₀ (show (2:ℚ)^j.val ≠ 0 from by positivity)
  rw [mul_left_comm, he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, aPow]
  have hi : 1 ≤ 31*q-j.val ∧ 31*q-j.val ≤ q*Bk m k.val ↔ 31*q-q*Bk m k.val ≤ j.val := by omega
  simp only [hi]
  split
  · rw [show j.val - (31*q-q*Bk m k.val) = q*Bk m k.val - (31*q-j.val) by omega]
  · rfl

end FifteenBeta
