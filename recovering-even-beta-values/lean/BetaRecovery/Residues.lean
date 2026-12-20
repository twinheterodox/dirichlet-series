module

public import BetaRecovery.FixedData

@[expose] public section
noncomputable section
namespace BetaRecovery
open Polynomial Finset

/-- Residues in the original variable, after clearing each row's denominators. -/
def residues (A D : ℤ[X]) : Prop :=
  (A.coeff 0 : ZMod 10007) = 4659 ∧ (A.coeff 16 : ZMod 10007) = 7959 ∧
  (D.coeff 0 : ZMod 10007) = 6079 ∧ (D.coeff 34 : ZMod 10007) = 8855 ∧
  ((A.resultant D 16 34 : ℤ) : ZMod 10007) = 8627

theorem residue_ne {x : ℤ} {z : ZMod 10007} (h : (x : ZMod 10007) = z) (hz : z ≠ 0) :
    x ≠ 0 := by rintro rfl; exact hz (h.symm.trans Int.cast_zero)

theorem scaled_coeff {A : ℤ[X]} {d k : ℕ} (hd : 0 < d) (hk : A.coeff k ≠ 0) :
    (rationalPoly A d).coeff k ≠ 0 := by
  rw [rationalPoly, coeff_C_mul, coeff_map, Int.coe_castRingHom]
  exact mul_ne_zero (inv_ne_zero (by positivity)) (Int.cast_ne_zero.mpr hk)

theorem degree_exact {A : ℤ[X]} {d k : ℕ} (hd : 0 < d) (hb : A.natDegree ≤ k)
    (hk : A.coeff k ≠ 0) : (rationalPoly A d).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans hb)) (scaled_coeff hd hk)

theorem certify {A D : ℤ[X]} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : A.natDegree ≤ 16) (hb : D.natDegree ≤ 34) (hr : residues A D) :
    (rationalPoly A d).natDegree = 16 ∧ (rationalPoly D e).natDegree = 34 ∧
    IsCoprime (rationalPoly A d) (rationalPoly D e) ∧
    (rationalPoly A d).coeff 0 ≠ 0 ∧ (rationalPoly D e).coeff 0 ≠ 0 := by
  obtain ⟨a,b,c,f,r⟩ := hr
  have x := degree_exact hd ha (residue_ne b (by decide))
  have y := degree_exact he hb (residue_ne f (by decide))
  have z := scaled_coeff hd (residue_ne a (by decide))
  refine ⟨x, y, ?_, z, scaled_coeff he (residue_ne c (by decide))⟩
  by_contra h
  have hne : rationalPoly A d ≠ 0 := fun eq => z (by rw [eq]; simp)
  have hzero := resultant_eq_zero_iff.mpr ⟨Or.inl hne,h⟩
  rw [x,y,rationalPoly,rationalPoly,resultant_C_mul_left,resultant_C_mul_right,
    resultant_map_map, Int.coe_castRingHom] at hzero
  exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by positivity)))
    (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by positivity)))
      (Int.cast_ne_zero.mpr (residue_ne r (by decide))))) hzero

end BetaRecovery
