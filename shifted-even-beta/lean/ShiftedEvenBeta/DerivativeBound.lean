module

public import ShiftedEvenBeta.BaseBound
public import ShiftedEvenBeta.SeriesBound
public import ShiftedEvenBeta.Assembly

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset

theorem major_num (B n b : ℕ) {y : ℚ} (hb : 0 < b) (hy : 4 * (n:ℚ) + 1/b ≤ y) :
    Major (atPoint y (numerator B n)) ((numerator B n).eval y) (oddTotientSum B * (5*n*b:ℚ)) := by
  have hb' : (0:ℚ) < b := Nat.cast_pos.mpr hb
  have h (d v j : ℕ) :
      Major (atPoint y (X+C (2*(j:ℚ) + v/(d:ℚ) - 4*n)))
        (eval y (X+C (2*(j:ℚ) + v/(d:ℚ) - 4*n))) b := by
    rw [atPoint_add, eval_add, eval_X, eval_C]
    have hh : 1/(b:ℚ) ≤ y + (2*(j:ℚ) + v/(d:ℚ) - 4*n) := by
      linarith only [hy, show 0 ≤ 2*(j:ℚ) + v/(d:ℚ) by positivity]
    exact Major.linear ((one_div_pos.mpr hb').trans_le hh) ((div_le_iff₀ hb').mp hh)
  unfold numerator
  simp only [map_prod, eval_prod]
  have he := Major.prod (denominators B) fun d _ ↦ Major.prod (classes d) fun v _ ↦
    Major.prod (range (5*n)) fun j _ ↦ h d v j
  have hr : (∑ d ∈ denominators B, ∑ _v ∈ classes d, ∑ _j ∈ range (5*n), (b:ℚ)) =
      oddTotientSum B * (5*n*b:ℚ) := by
    unfold oddTotientSum
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [sum_const, classes_card (mem_denominators.mp hd).1, sum_const, card_range]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rwa [hr] at he

theorem major_den (a n : ℕ) {y : ℚ} (hy : 1 ≤ y) :
    Major (atPoint y (denominator a n))⁻¹ ((denominator a n).eval y)⁻¹ (((n:ℚ)+1)*a) := by
  unfold denominator
  simp only [map_prod, Major.inv_prod, map_pow, ← PowerSeries.inv_pow, atPoint_add, eval_prod,
    eval_pow, eval_add, eval_X, eval_C, ← prod_inv_distrib]
  have he := Major.prod (range (n+1)) fun j _ ↦
    (Major.inverse_linear (by linarith [Nat.cast_nonneg (α := ℚ) j] : 1 ≤ y+2*j)).pow a
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one,
    inv_pow, prod_inv_distrib] using he

def weightSize {J : ℕ} (z : Fin (J+1) → ℤ) : ℚ :=
  (1 + ∑ k, |(z k : ℚ)|) * 2^(2*J)

theorem weightSize_pos {J : ℕ} (z : Fin (J+1) → ℤ) : 0 < weightSize z := by
  unfold weightSize
  positivity

theorem major_lift {J n : ℕ} (z : Fin (J+1) → ℤ) {y : ℚ} (hy : 1 ≤ y) (hn : (n:ℚ) ≤ y) :
    Major (atPoint y (lifted z n)) (weightSize z * y^(2*J)) (2*J) := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  let w (k : Fin (J+1)) := |(z k : ℚ)| * (2*y)^(2*J)
  have hw : ∑ k, w k ≤ weightSize z * y^(2*J) := by
    unfold w weightSize
    rw [← sum_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine Major.mono ?_ hw le_rfl
  rw [lifted, homogeneousMultiplier, Polynomial.map_sum, map_sum]
  apply Major.sum _ (by positivity)
  intro k _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X,
    Int.coe_castRingHom, map_mul (atPoint y), map_pow (atPoint y), atPoint_C, atPoint_add,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hh := (Major.linear (by positivity : 0 < y+n) (by linarith : 1 ≤ (y+(n:ℚ))*1)).pow (2*k.val)
  refine ((Major.constant _).mul hh).mono ?_ ?_
  · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) n)]
    have he : (2*y)^(2*J) = (2*y)^(2*J-2*k.val) * (2*y)^(2*k.val) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    unfold w
    rw [he, mul_assoc]
    have hn' : (n:ℚ) ≤ 2*y := by linarith
    have hn'' : y+(n:ℚ) ≤ 2*y := by linarith
    gcongr
  · push_cast
    have hk : (k.val:ℚ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
    linarith

def derivativeSize (B m a b J : ℕ) := 1 + 2*J + m * oddTotientSum B * 5*b + a

/-- A fixed divided derivative costs at most a polynomial in n. -/
theorem valueAt_bound {B m a n b J : ℕ} (hm : Odd m) (hb : 0 < b)
    {z : Fin (J+1) → ℤ} {c : Pole n → Fin a → ℚ} (hc : IsPoleExpansion B m a n (lifted z n) c)
    {y : ℚ} (hy : 4 * (n:ℚ) + 1/b ≤ y) (hy' : 1 ≤ y) :
    |valueAt m c y| ≤ weightSize z * y^(2*J) * baseValue B m a n y *
      ((derivativeSize B m a b J:ℚ)*((n:ℚ)+1))^(m-1) := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy'
  have hy₁ : 4*(n:ℚ) < y := lt_of_lt_of_le (by have := Nat.cast_pos (α := ℚ) |>.mpr hb; simp; positivity) hy
  have ht (i : Pole n) : y ≠ polePoint i := by
    unfold polePoint
    linarith [Nat.cast_nonneg (α := ℚ) i.val]
  have hf := (((Major.constant (normalization B m a n)).mul
    (major_lift z hy' (by linarith [Nat.cast_nonneg (α := ℚ) n]))).mul
      ((major_num B n b hb hy).pow m)).mul (major_den a n hy')
  rw [valueAt_eq_coeff hm hc ht, weightedNumerator]
  simp only [map_mul (atPoint y), map_pow (atPoint y), atPoint_C]
  rw [abs_of_pos (normalization_pos ..)] at hf
  have he : normalization B m a n * (weightSize z * y^(2*J)) * ((numerator B n).eval y)^m *
      ((denominator a n).eval y)⁻¹ = weightSize z * y^(2*J) * baseValue B m a n y := by
    unfold baseValue
    ring
  rw [he] at hf
  refine (hf.mono le_rfl ?_).bound (m-1)
  unfold derivativeSize
  push_cast
  nlinarith only [show (0:ℚ) ≤ m * (oddTotientSum B:ℚ)*b by positivity,
    show (0:ℚ) ≤ J*(n:ℚ) by positivity, Nat.cast_nonneg (α := ℚ) n]

end ShiftedEvenBeta
