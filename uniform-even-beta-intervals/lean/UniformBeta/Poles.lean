module

public import UniformBeta.Series
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
namespace UniformBeta
open FifteenBeta.IntervalSeed BetaCommon PowerSeries Finset
open PoweredBeta (Pole local_series localMap)
open FifteenBeta (trimmed numerator expansion_exists)
noncomputable section

def raw (a : Code) := product a.roots * C (a.u : F)

def fraction (a b : Code) : PowerSeries F := raw a * ((raw b)^31)⁻¹

theorem code_power (a : Code) (n : ℕ) :
    ((a.pow n).u : F) = (a.u : F)^n := by
  induction n with
  | zero => simp [Code.pow,Code.one]
  | succ n ih =>
    change (((a.u * (a.pow n).u) % (67:ℕ) : ℤ) : ZMod 67) = _
    rw [ZMod.intCast_mod,Int.cast_mul,ih,pow_succ']

theorem raw_power (a : Code) (n : ℕ) : raw (a.pow n) = raw a ^ n := by
  rw [raw,product_pow,code_power,raw,mul_pow,map_pow]

theorem tracked {q : ℕ} {a b : Code}
    (ha : a.v = 40) (hb : b.v = 1) (hr : b.roots = [-2])
    (hb0 : constantCoeff (raw b) ≠ 0) {N D G : PowerSeries ℚ}
    (hn : Codes N (a.pow q)) (hd : Codes D (b.pow (31*q)))
    (he : G*D = N) :
    Rel (C (((P:ℚ)^(9*q))⁻¹) * G) (fraction a b ^ q) := by
  obtain ⟨U,hu,hcu,hu'⟩ := hn
  obtain ⟨V,hv',hcv,hd'⟩ := hd
  let A := roots (a.pow q).roots * U
  let B := roots (b.pow (31*q)).roots * V
  let T := C (((P:ℚ)^(9*q))⁻¹) * G
  have ht : T * B = A := by
    apply mul_left_cancel₀ (show C ((P:ℚ)^(40*q)) ≠ 0 by
      intro h
      have h' := congrArg constantCoeff h
      rw [constantCoeff_C, map_zero] at h'
      exact (by unfold P; positivity : (P:ℚ)^(40*q) ≠ 0) h')
    rw [hu',hd',val_pow,val_pow,ha,hb,one_mul] at he
    unfold A B T
    rw [← he]
    have ht' : (P:ℚ)^(40*q) * ((P:ℚ)^(9*q))⁻¹ = (P:ℚ)^(31*q) := by
      rw [show 40*q = 31*q+9*q by omega, pow_add, mul_assoc, mul_inv_cancel₀
        (by unfold P; positivity : (P:ℚ)^(9*q) ≠ 0), mul_one]
    rw [← mul_assoc, ← mul_assoc _ _ G, ← map_mul, ht']
    ring
  obtain ⟨_,h0⟩ := denominator_unit b hr (31*q) hv'

  have hA : Rel A (raw a ^ q) := by
    rw [← raw_power]
    exact (roots_red _).mul (Rel.unit hu hcu)
  have hB : Rel B (raw b ^ (31*q)) := by
    rw [← raw_power]
    exact (roots_red _).mul (Rel.unit hv' hcv)
  refine Rel.cancel (B := B) (b := raw b ^ (31*q)) ?_ hB h0
  change Rel (T*B) _
  rw [ht,fraction,mul_pow,pow_mul (raw b) 31 q,mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ (by rw [map_pow]; exact pow_ne_zero _ hb0),
    one_pow,mul_one]
  exact hA

theorem reduced_poles {q : ℕ} (hq : 0 < q) (i : Pole 96) {a b : Code}
    (he : numCode i.val = a ∧ denCode i.val = b)
    (ha : a.v = 40) (hb : b.v = 1) (hr : b.roots = [-2])
    (hb0 : constantCoeff (raw b) ≠ 0) (j : Fin (31*q)) :
    Red (((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * trimmed hq i j)
      (coeff j.val (fraction a b ^ q)) := by
  obtain ⟨F,hF,h⟩ := local_series (c := trimmed hq)
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec i
  have hx := congrArg (rescale (P:ℚ)) h
  rw [map_mul] at hx
  change rescale _ F * localMap P i.val _ = localMap P i.val _ at hx
  rw [map_pow] at hx
  have hn := (numerator_codes i.val).pow q
  have hd := denominator_codes i (31*q)
  rw [he.1] at hn
  rw [he.2] at hd
  have hm := tracked ha hb hr hb0 hn hd hx j.val
  rwa [coeff_C_mul,coeff_rescale,hF,← mul_assoc] at hm

end
end UniformBeta
