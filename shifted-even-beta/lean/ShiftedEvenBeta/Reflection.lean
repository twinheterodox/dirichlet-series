module

public import ShiftedEvenBeta.OddGrid

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset

/-- The reversal on a block of length 5n combines with v ↦ 2d − v.
Each reduced class supplies one minus sign when n is odd. -/
theorem numerator_reflect {B n : ℕ} (hB : 0 < B) (hn : Odd n) (t : ℚ) :
    (numerator B n).eval (-2 * (n : ℚ) - t) = -(numerator B n).eval t := by
  let F (u : ℚ) (d v j : ℕ) := u + (2 * (j : ℚ) + (v : ℚ) / d - 4 * n)
  let z := -2 * (n : ℚ) - t
  have hl : Odd (5*n) := Nat.odd_mul.mpr ⟨by decide, hn⟩
  have he (d : ℕ) (hd : d ∈ denominators B) :
      (∏ v ∈ classes d, ∏ j ∈ range (5*n), F z d v j) =
        (-1 : ℚ)^d.totient * ∏ v ∈ classes d, ∏ j ∈ range (5*n), F t d v j := by
    have ho := (mem_denominators.mp hd).1
    have hd₀ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
    calc
      _ = ∏ v ∈ classes d, -(∏ j ∈ range (5*n), F t d (2*d-v) j) := by
        apply prod_congr rfl
        intro v hv
        have hv' := (mem_classes.mp hv).1
        calc
          _ = ∏ j ∈ range (5*n), -F t d (2*d-v) (5*n-1-j) := by
            apply prod_congr rfl
            intro j hj
            have hj' := mem_range.mp hj
            dsimp only [F, z]
            rw [Nat.cast_sub (by omega : j ≤ 5*n-1), Nat.cast_sub (by omega : 1 ≤ 5*n),
              Nat.cast_sub hv'.le]
            push_cast
            field_simp
            ring
          _ = _ := by rw [prod_neg, card_range, hl.neg_one_pow, neg_one_mul, prod_range_reflect]
      _ = _ := by
        rw [prod_neg, classes_card ho, prod_classes_reflect d (fun v ↦ ∏ j ∈ range (5*n), F t d v j)]
  simp only [numerator, eval_prod, eval_add, eval_X, eval_C]
  change (∏ d ∈ denominators B, ∏ v ∈ classes d, ∏ j ∈ range (5*n), F z d v j) = _
  rw [prod_congr rfl he, prod_mul_distrib, prod_pow_eq_pow_sum,
    show (∑ d ∈ denominators B, d.totient) = oddTotientSum B from rfl,
    (totientSum_odd hB).neg_one_pow, neg_one_mul]

theorem denominator_reflect {a : ℕ} (ha : Even a) (n : ℕ) (t : ℚ) :
    (denominator a n).eval (-2 * (n : ℚ) - t) = (denominator a n).eval t := by
  simp only [denominator, eval_prod, eval_pow, eval_add, eval_X, eval_C]
  let F (h : ℕ) := t + 2 * (h : ℚ)
  calc
    _ = ∏ h ∈ range (n+1), F (n+1-1-h)^a := by
      apply prod_congr rfl
      intro h hh
      rw [← ha.neg_pow (F _)]
      dsimp only [F]
      rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hh))]
      congr 1
      ring
    _ = _ := prod_range_reflect (fun h ↦ F h ^ a) (n+1)

/-- An odd grid does not meet any even pole, including zero. -/
theorem grid_ne_pole {b j : ℕ} (hb : 0 < b) (hj : Odd j) (n h : ℕ) :
    4 * (n : ℚ) - (j : ℚ) / b ≠ -2 * (h : ℚ) := by
  intro he
  have he' : (j : ℚ) / b = 2 * (2 * (n : ℚ) + h) := by linarith
  rw [div_eq_iff (by exact_mod_cast hb.ne' : (b : ℚ) ≠ 0), mul_assoc] at he'
  have hnat : j = 2 * ((2*n+h)*b) := by exact_mod_cast he'
  have := Nat.odd_iff.mp hj
  omega

theorem numerator_eval_pole_ne_zero (B n h : ℕ) :
    (numerator B n).eval (-2 * (h : ℚ)) ≠ 0 := by
  simp only [numerator, eval_prod, eval_add, eval_X, eval_C]
  apply prod_ne_zero_iff.mpr
  intro d hd
  have hd' := (mem_denominators.mp hd).1.pos
  apply prod_ne_zero_iff.mpr
  intro v hv
  have hv' := (mem_classes.mp hv).2.1
  apply prod_ne_zero_iff.mpr
  intro j _ he
  have hz := grid_ne_pole hd' (show Odd (2 * (j*d) + v) from (even_two.mul_right _).add_odd hv') n h
  push_cast at hz
  rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hd'.ne')] at hz
  apply hz
  linarith

end ShiftedEvenBeta
