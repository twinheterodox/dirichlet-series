module

public import PoweredBeta.SeriesBound
public import PoweredBeta.Coordinates

@[expose] public section
noncomputable section
namespace PoweredBeta
open Polynomial Finset BetaCommon

theorem major_pair {n : ℕ} {y z : ℚ} (ha : 1 ≤ y + n - z) (hb : 1 ≤ y + n + z) :
    Major (atPoint y (pair n z)) ((pair n z).eval y) 2 := by
  have ht : atPoint y X = PowerSeries.X + PowerSeries.C y := by
    simpa using atPoint_linear y 0
  simp only [pair, map_mul, map_add, map_sub, atPoint_C, ht, eval_mul, eval_sub, eval_add, eval_X, eval_C]
  rw [add_assoc PowerSeries.X, ← map_add, add_sub_assoc PowerSeries.X, ← map_sub,
    add_assoc PowerSeries.X, ← map_add]
  rw [show (2:ℚ) = 1+1 by norm_num]
  exact (Major.linear (zero_lt_one.trans_le ha) (by rwa [mul_one])).mul
    (Major.linear (zero_lt_one.trans_le hb) (by rwa [mul_one]))

theorem major_fill (d : ℕ) {y : ℚ} (hy : 1 ≤ y) :
    Major (atPoint y (filler d)) ((filler d).eval y) (3408*d) := by
  simp only [filler, map_prod, eval_prod]
  have hw : ∀ k ∈ widths, k ≤ 46 := by decide
  have h (k : ℕ) (hk : k ∈ widths) (j : ℕ) (hj : j ∈ range (3*k*d)) :
      Major (atPoint y (pair (480*d) (480*(d:ℚ)-2*j)))
      ((pair (480*d) (480*(d:ℚ)-2*j)).eval y) 2 := by
    have hj' : j ≤ 138*d := (mem_range.mp hj).le.trans (Nat.mul_le_mul_right _ (by
      have := hw k hk; omega))
    have hc : (j:ℚ) ≤ 138*d := by exact_mod_cast hj'
    apply major_pair <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℚ) j]
  have ht := Major.prod widths fun k hk ↦ Major.prod _ (h k hk)
  have he : (∑ k ∈ widths, ∑ _j ∈ range (3*k*d), (2:ℚ)) = 3408*d := by
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← sum_mul, ← sum_mul, ← mul_sum, ← Nat.cast_sum, widths_sum]
    ring
  rwa [he] at ht

theorem major_num (d : ℕ) {y : ℚ} (hy : 1120*(d:ℚ)+2 ≤ y) :
    Major (atPoint y (numerator d 1)) ((numerator d 1).eval y) (8208*d+7) := by
  have hy' : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have hp (j : ℕ) (hj : j ∈ range (800*d+1)) :
      Major (atPoint y (pair (480*d) (2*(j:ℚ)+1)))
        ((pair (480*d) (2*(j:ℚ)+1)).eval y) 2 := by
    have he : (j:ℚ) ≤ 800*d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    apply major_pair <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℚ) j]
  have hc : Major (atPoint y (X+C ((480*d:ℕ):ℚ))) (eval y (X+C ((480*d:ℕ):ℚ))) 1 := by
    have ht : atPoint y X = PowerSeries.X + PowerSeries.C y := by
      simpa using atPoint_linear y 0
    rw [map_add, ht, atPoint_C, add_assoc, ← map_add, eval_add, eval_X, eval_C]
    apply Major.linear <;> linarith [Nat.cast_nonneg (α := ℚ) (480*d)]
  have ht := (hc.mul ((Major.prod _ hp).pow 3)).mul (major_fill d hy')
  rw [numerator, map_mul, map_mul, map_pow, map_prod, eval_mul, eval_mul, eval_pow, eval_prod]
  refine ht.mono le_rfl ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

theorem major_den (a n : ℕ) {y : ℚ} (hy : 1 ≤ y) :
    Major (atPoint y (denominator a n))⁻¹ ((denominator a n).eval y)⁻¹ (((n:ℚ)+1)*a) := by
  simp only [denominator, poleFactor, map_prod, Major.inv_prod, map_pow, ← PowerSeries.inv_pow,
    atPoint_linear, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  have he := Major.prod (univ : Finset (Pole n)) fun i _ ↦
    (Major.inverse_linear (by unfold polePoint; linarith [Nat.cast_nonneg (α := ℚ) i.val] :
      1 ≤ y - polePoint i)).pow a
  simpa only [sum_const, card_univ, Pole, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one, inv_pow, prod_inv_distrib] using he

def base (d : ℕ) (y : ℚ) :=
  (numerator d 1).eval y * ((denominator 35 (480*d)).eval y)⁻¹

theorem major_value {q d : ℕ} (hq : 0 < q) {y : ℚ} (hy : 1120*(d:ℚ)+2 ≤ y) :
    |valueAt (2*q+1) (poles hq d) y| ≤ base d y ^ q * (q * (25008*(d:ℚ)+42))^(2*q) := by
  have hy' : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have hp (i : Pole (480*d)) : y ≠ polePoint i := by
    unfold polePoint; linarith [Nat.cast_nonneg (α := ℚ) i.val]
  have h := ((major_num d hy).mul (major_den 35 (480*d) hy')).pow q
  have he : denominator (35*q) (480*d) = denominator 35 (480*d)^q := by
    simp only [denominator, poleFactor, ← prod_pow, pow_mul]
  rw [valueAt_eq_coeff (c := poles hq d) (show Odd (2*q+1) from ⟨q,rfl⟩)
    (expansion_exists (d := d) hq (le_refl 1)).choose_spec hp,
    Nat.add_sub_cancel, he, map_pow, map_pow, ← PowerSeries.inv_pow, ← mul_pow]
  apply (h.mono le_rfl (T := q * (25008*(d:ℚ)+42)) ?_).bound
  push_cast; exact le_of_eq (by ring)

end PoweredBeta
