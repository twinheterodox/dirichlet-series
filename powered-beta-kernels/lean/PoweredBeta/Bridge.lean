module

public import PoweredBeta.Coordinates
public import PoweredBeta.Extra
public import PoweredBeta.PowerBounds

@[expose] public section
noncomputable section
namespace PoweredBeta
open Finset BetaIrr BetaIrr.I3 BetaCommon PowerSeries
variable {n q : ℕ}

theorem change_origin (k : Pole n) (P : Polynomial ℚ) :
    PF.shiftPS (cen k.val) (substOdd P) = rescale 2 (atPoint (polePoint k) P) := by
  have hc (a : ℚ) : rescale 2 (C a) = C a := by
    ext i
    rw [coeff_rescale]
    cases i <;> simp
  have h : (PF.shiftPS (cen k.val)).comp substOdd =
      (rescale 2).comp (atPoint (polePoint k)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, odd_C, PF.shiftPS_C, atPoint_C, hc]
    · have hX : atPoint (polePoint k) Polynomial.X = X + C (polePoint k) := by
        simpa using atPoint_linear (polePoint k) 0
      rw [RingHom.comp_apply, odd_X, map_add, map_mul, PF.shiftPS_C, PF.shiftPS_X,
        PF.shiftPS_C, RingHom.comp_apply, hX, map_add, hc, rescale_X]
      rw [show polePoint k = 2 * cen k.val + 1 by unfold cen polePoint; ring, map_add, map_mul]
      ring
  exact DFunLike.congr_fun h P

theorem den_power (n q : ℕ) : denominator 35 n ^ q = denominator (35*q) n := by
  simp only [denominator, poleFactor, ← prod_pow, pow_mul]

theorem cross_power (m q : ℕ) (k : Pole (nOf m)) :
    C ((2:ℚ)^(H m*q)) * rescale 2 (atPoint (polePoint k) (numerator (m+1) 1 ^ q)) *
        PF.shiftPS (cen k.val) (Dpoly m) ^ q =
    PF.shiftPS (cen k.val) (Npoly m) ^ q *
        rescale 2 (atPoint (polePoint k) (denominator (35*q) (nOf m))) := by
  rw [← change_origin, ← change_origin, ← den_power, map_pow, map_pow, map_pow, map_pow,
    map_pow, map_ofNat, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
  simpa only [map_mul, map_pow, map_ofNat] using
    congrArg (fun a ↦ PF.shiftPS (cen k.val) a ^ q) (cross m)

theorem other_ne (k : Pole n) (S : ℕ) :
    rescale 2 (atPoint (polePoint k) (otherPoleFactors polePoint S k)) ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
    atPoint_constant, otherPoleFactors, Polynomial.eval_prod, map_zero] at h0
  apply (prod_ne_zero_iff.mpr ?_) h0
  intro i hi
  rw [poleFactor, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he ↦ ne_of_mem_erase hi (polePoint_injective n he.symm)))

theorem den_local (k : Pole n) (S : ℕ) :
    rescale 2 (atPoint (polePoint k) (denominator S n)) =
    (C 2 * X)^S * rescale 2 (atPoint (polePoint k) (otherPoleFactors polePoint S k)) := by
  have hh : denominator S n = poleFactor polePoint S k * otherPoleFactors polePoint S k :=
    (mul_prod_erase _ _ (mem_univ k)).symm
  rw [hh, map_mul, map_mul, poleFactor, map_pow, atPoint_linear, sub_self, map_zero,
    add_zero, map_pow, rescale_X]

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
    ∃ F : PowerSeries ℚ, (∀ j : Fin (35*q), coeff j.val F = poles hq (m+1) k j) ∧
    C ((2:ℚ)^(H m*q)) * rescale 2 F =
      C (2^(35*q)) * (X^(35*q - q*Bk m k.val) * fSeries m k.val ^ q) := by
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
  apply cancel_cross (other_ne k (35*q)) (pow_ne_zero q (right_ne_zero_of_mul_eq_one hd))
    (by rw [mul_comm q]; exact Nat.mul_le_mul_right _ (Bk_le m k.val))
  have hc := cross_power m q k
  change _ * _ * t (Dpoly m)^q = t (Npoly m)^q * _ at hc
  rw [hD, hN, den_local] at hc
  rw [← map_mul]
  rw [hv]
  exact hc

/-- Each change of pole order contributes its own power of two. -/
theorem coefficient_bridge (m : ℕ) (hq : 0 < q) (k : Pole (nOf m)) (j : Fin (35*q)) :
    2^(H m*q) * poles hq (m+1) k j =
      2^(35*q-j.val) * aPow m q (35*q-j.val) k.val := by
  obtain ⟨F,hF,h⟩ := coefficient_series m hq k
  have he := congrArg (coeff j.val) h
  rw [coeff_C_mul, coeff_rescale, hF, coeff_C_mul, coeff_X_pow_mul'] at he
  have hj := j.isLt
  have hb : q*Bk m k.val ≤ 35*q := by
    rw [mul_comm q]; exact Nat.mul_le_mul_right _ (Bk_le m k.val)
  apply mul_left_cancel₀ (show (2:ℚ)^j.val ≠ 0 from by positivity)
  rw [mul_left_comm, he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, aPow]
  have hi : 1 ≤ 35*q-j.val ∧ 35*q-j.val ≤ q*Bk m k.val ↔ 35*q-q*Bk m k.val ≤ j.val := by omega
  simp only [hi]
  split
  · rw [show j.val - (35*q-q*Bk m k.val) = q*Bk m k.val - (35*q-j.val) by omega]
  · rfl

end PoweredBeta
