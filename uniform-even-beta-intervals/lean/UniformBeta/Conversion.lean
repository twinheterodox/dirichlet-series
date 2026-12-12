module

public import UniformBeta.Weights
public import UniformBeta.Cartier

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric
open PowerSeries FifteenBeta.IntervalSeed

theorem large_power (k : ℕ) :
    (C (-2)+X : PowerSeries F)^(67^k) = C (-2)+X^(67^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,ih,frobenius_series,map_add,expand_C,map_pow,expand_X,
        ← pow_mul,Nat.mul_comm 67]

theorem geometric_cancel {q r : ℕ} (h : 2*r+1 ≤ 3*q) :
    basePoly^q * (PowerSeries.mk 1)^(2*r+1) =
      (1-X)^(3*q-2*r-1) * (1+X)^(3*q) * (C (-3)+X)^(3*q) := by
  have hg : (1-X : PowerSeries F)^(3*q) * (PowerSeries.mk 1)^(2*r+1) =
      (1-X)^(3*q-2*r-1) := by
    conv => lhs; lhs; arg 2; rw [show 3*q = 3*q-2*r-1+(2*r+1) by omega]
    rw [pow_add,mul_assoc,← mul_pow,mul_comm (1-X),mk_one_mul_one_sub_eq_one,one_pow,mul_one]
  rw [basePoly,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    mul_right_comm,mul_right_comm _ ((1+X)^(3*q)),hg]

theorem clear_power {i b u q r : ℕ} (h : validRow i b u) (he : 2*r+1 ≤ 3*q)
    (ht : (31-b)*q ≤ 67^4) :
    (fraction (numCode i) (denCode i)^q * (PowerSeries.mk 1)^(2*r+1)) *
        (C (-2)+X)^(67^4) =
      C ((-(u:F))^q) * (X^((31-b)*q) * products (3*q-2*r-1) (3*q) (67^4-(31-b)*q)) := by
  let D : PowerSeries F := C (-2)+X
  have hd : D^(67^4) = (D^(31-b))^q * D^(67^4-(31-b)*q) := by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le ht]
  change (_ * _) * D^(67^4) = _
  rw [hd,← mul_assoc,mul_right_comm _ ((PowerSeries.mk 1)^(2*r+1)),← mul_pow]
  unfold D
  rw [cleared h,mul_pow,mul_pow,← pow_mul,← map_pow,
    mul_assoc _ (basePoly^q),geometric_cancel he, products]
  simp only [mul_assoc]

theorem score_formula {i b u q r : ℕ} (h : validRow i b u)
    (hq : 0 < q) (hr : 8*r ≤ 9*q) (hm : q ≤ 18000) :
    score q r (fraction (numCode i) (denCode i)) * (-2) =
      (-(u:F))^q * coeff (b*q-1) (products (3*q-2*r-1) (3*q) (67^4-(31-b)*q)) := by
  obtain ⟨_,_,_,hb,hb',_⟩ := id h
  have h1 := Nat.mul_le_mul_right q hb
  have h2 := Nat.mul_le_mul_right q hb'
  have ht : (31-b)*q = 31*q-b*q := Nat.sub_mul _ _ _
  have hN : 31*q < 67^4 := by omega
  have hh := congrArg (coeff (31*q-1)) (clear_power (q:=q) (r:=r) h (by omega) (by omega))
  rw [large_power,mul_add,map_add,coeff_mul_C,coeff_mul_X_pow',ite_eq_right (by omega),add_zero,
    coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),show 31*q-1-(31-b)*q = b*q-1 by omega] at hh
  rw [score,totals_geom (by omega),mul_assoc,← pow_succ]
  exact hh

theorem fast_pow {u : ℕ} (hu : u < 67) (hu' : (u:F) ≠ 0) (q : ℕ) :
    (((67-u)^(q%66) : ℕ) : F) = (-(u:F))^q := by
  have he : (-(u:F))^66 = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hu')
  rw [Nat.cast_pow,Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]
  conv => rhs; arg 2; rw [← Nat.mod_add_div q 66]
  rw [pow_add,pow_mul,he,one_pow,mul_one]

theorem row_correct {i b u q r : ℕ} (h : validRow i b u)
    (hq : 0 < q) (hr : 8*r ≤ 9*q) (hm : q ≤ 18000) :
    (row q r b u : F) = contribution i q r (numCode i) (denCode i) := by
  obtain ⟨_,_,_,hb,hb',hu,hu',hs⟩ := id h
  have h1 := Nat.mul_le_mul_right q hb
  have h2 := Nat.mul_le_mul_right q hb'
  have ht : (31-b)*q = 31*q-b*q := Nat.sub_mul _ _ _
  have hp := packed_correct 4 (b*q-1) (3*q-2*r-1) (3*q) (67^4-(31-b)*q) 1
    (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)
  rw [Polynomial.eval_one,castPS,Polynomial.map_one,Polynomial.coe_one,one_mul] at hp
  rw [row,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,fast_pow hu hu',hp,
      mul_assoc,← score_formula h hq hr hm,mul_left_comm,hs,contribution]
  ring

end UniformBeta.Numeric
