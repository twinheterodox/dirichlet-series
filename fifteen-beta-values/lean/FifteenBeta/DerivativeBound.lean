module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import PoweredBeta.DerivativeBound
public import FifteenBeta.Coordinates

@[expose] public section
noncomputable section
namespace FifteenBeta
open Polynomial Finset BetaCommon

open PoweredBeta (pair Major major_pair major_den Pole polePoint atPoint atPoint_linear
  atPoint_C denominator valueAt valueAt_eq_coeff)

theorem major_fill (d : ℕ) {y : ℚ} (hy : 1 ≤ y) :
    Major (atPoint y (filler d)) ((filler d).eval y) (930*d) := by
  simp only [filler, map_prod, eval_prod]
  have hw : ∀ k ∈ widths, k ≤ 30 := by decide
  have h (k : ℕ) (hk : k ∈ widths) (j : ℕ) (hj : j ∈ range (k*d)) :
      Major (atPoint y (pair (96*d) (96*(d:ℚ)-2*j)))
      ((pair (96*d) (96*(d:ℚ)-2*j)).eval y) 2 := by
    have hj' : j ≤ 30*d := (mem_range.mp hj).le.trans (Nat.mul_le_mul_right _ (by
      have := hw k hk; omega))
    have hc : (j:ℚ) ≤ 30*d := by exact_mod_cast hj'
    apply major_pair <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℚ) j]
  have ht := Major.prod widths fun k hk ↦ Major.prod _ (h k hk)
  have he : (∑ k ∈ widths, ∑ _j ∈ range (k*d), (2:ℚ)) = 930*d := by
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
    rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, widths_sum]
    ring
  rwa [he] at ht

theorem major_num (d : ℕ) {y : ℚ} (hy : 144*(d:ℚ)+2 ≤ y) :
    Major (atPoint y (numerator d 1)) ((numerator d 1).eval y) (1650*d+7) := by
  have hy' : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have hp (j : ℕ) (hj : j ∈ range (120*d+1)) :
      Major (atPoint y (pair (96*d) (2*(j:ℚ)+1)))
        ((pair (96*d) (2*(j:ℚ)+1)).eval y) 2 := by
    have he : (j:ℚ) ≤ 120*d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    apply major_pair <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℚ) j]
  have hc : Major (atPoint y (X+C ((96*d:ℕ):ℚ))) (eval y (X+C ((96*d:ℕ):ℚ))) 1 := by
    have ht : atPoint y X = PowerSeries.X + PowerSeries.C y := by
      simpa using atPoint_linear y 0
    rw [map_add, ht, atPoint_C, add_assoc, ← map_add, eval_add, eval_X, eval_C]
    apply Major.linear <;> linarith [Nat.cast_nonneg (α := ℚ) (96*d)]
  have ht := (hc.mul ((Major.prod _ hp).pow 3)).mul (major_fill d hy')
  rw [numerator, map_mul, map_mul, map_pow, map_prod, eval_mul, eval_mul, eval_pow, eval_prod]
  refine ht.mono le_rfl ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

def base (d : ℕ) (y : ℚ) :=
  (numerator d 1).eval y * ((denominator 31 (96*d)).eval y)⁻¹

theorem major_value {q d : ℕ} (hq : 0 < q) {y : ℚ} (hy : 144*(d:ℚ)+2 ≤ y) :
    |valueAt (2*q+1) (poles hq d) y| ≤ base d y ^ q * (q * (4626*(d:ℚ)+38))^(2*q) := by
  have hy' : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have hp (i : Pole (96*d)) : y ≠ polePoint i := by
    unfold polePoint; linarith [Nat.cast_nonneg (α := ℚ) i.val]
  have h := ((major_num d hy).mul (major_den 31 (96*d) hy')).pow q
  have he : denominator (31*q) (96*d) = denominator 31 (96*d)^q := by
    simp only [denominator, poleFactor, ← prod_pow, pow_mul]
  rw [valueAt_eq_coeff (c := poles hq d) (show Odd (2*q+1) from ⟨q,rfl⟩)
    (expansion_exists (d := d) hq (le_refl 1)).choose_spec hp,
    Nat.add_sub_cancel, he, map_pow, map_pow, ← PowerSeries.inv_pow, ← mul_pow]
  apply (h.mono le_rfl (T := q * (4626*(d:ℚ)+38)) ?_).bound
  push_cast; exact le_of_eq (by ring)

end FifteenBeta
