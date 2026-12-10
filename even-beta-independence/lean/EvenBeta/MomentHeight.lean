module

public import EvenBeta.LaurentMoments
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Integer coefficients for the exact equations at the logarithmic
expansion point. A power of the ordinary LCM clears the logarithm
coefficients up to the prescribed degree. -/

namespace EvenBeta

open PowerSeries

private def integers : Subring ℚ := (Int.castRingHom ℚ).range

private theorem intCast_mem_integers (z : ℤ) : (z : ℚ) ∈ integers :=
  RingHom.mem_range_self (Int.castRingHom ℚ) z

private theorem natCast_mem_integers (n : ℕ) : (n : ℚ) ∈ integers := by
  exact_mod_cast intCast_mem_integers (n : ℤ)

private theorem coeff_mul_mem_integers {f g : PowerSeries ℚ} {m : ℕ}
    (hf : ∀ k ≤ m, coeff k f ∈ integers) (hg : ∀ k ≤ m, coeff k g ∈ integers)
    {k : ℕ} (hk : k ≤ m) : coeff k (f * g) ∈ integers := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Subring.sum_mem
  intro j hj
  exact integers.mul_mem (hf j ((Finset.mem_range_succ_iff.mp hj).trans hk))
    (hg (k - j) ((Nat.sub_le ..).trans hk))

private theorem coeff_pow_mem_integers {f : PowerSeries ℚ} {m : ℕ}
    (hf : ∀ k ≤ m, coeff k f ∈ integers) (i k : ℕ) (hk : k ≤ m) :
    coeff k (f ^ i) ∈ integers := by
  induction i generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact integers.one_mem
    · exact integers.zero_mem
  | succ i ih =>
    rw [pow_succ]
    exact coeff_mul_mem_integers ih hf hk

private noncomputable def clearedLog (m : ℕ) : PowerSeries ℚ :=
  C (Nat.lcmUpto m : ℚ) * (-log ℚ)

private theorem coeff_clearedLog_mem_integers (m k : ℕ) (hk : k ≤ m) :
    coeff k (clearedLog m) ∈ integers := by
  rw [clearedLog, coeff_C_mul, map_neg, coeff_log]
  by_cases hk₀ : k = 0
  · simp only [hk₀, ite_true, neg_zero, mul_zero]
    exact integers.zero_mem
  rw [ite_eq_right hk₀, Algebra.algebraMap_self_apply]
  have hdvd : k ∣ Nat.lcmUpto m :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk₀, hk⟩)
  obtain ⟨z, hz⟩ := hdvd
  rw [hz, Nat.cast_mul]
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast hk₀
  have he : (k : ℚ) * (z : ℚ) * -((-1 : ℚ) ^ (k + 1) / (k : ℚ)) =
      -((z : ℚ) * (-1 : ℚ) ^ (k + 1)) := by field_simp
  rw [he]
  exact integers.neg_mem (integers.mul_mem (natCast_mem_integers z)
    (integers.pow_mem (integers.neg_mem integers.one_mem) _))

private theorem coeff_one_add_X_pow (j k : ℕ) :
    coeff k ((1 + X : PowerSeries ℚ) ^ j) = (j.choose k : ℚ) := by
  have he : (((1 + Polynomial.X : Polynomial ℚ) ^ j : Polynomial ℚ) : PowerSeries ℚ) =
      (1 + X : PowerSeries ℚ) ^ j := by simp
  rw [← he, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Uniform integer multiplier for all pole orders through `a`. -/
def momentScale (a m : ℕ) : ℕ := a.factorial * Nat.lcmUpto m ^ a

theorem momentScale_pos (a m : ℕ) : 0 < momentScale a m :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.lcmUpto_pos _) _)

private theorem scaled_logarithmicTerm_eq {a m i j : ℕ} (hi : i ≤ a) :
    ∃ b : ℕ, C (momentScale a m : ℚ) * logarithmicTerm i j =
      C (b : ℚ) * (clearedLog m ^ i * (1 + X) ^ j) := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hi
  refine ⟨q * Nat.lcmUpto m ^ (a - i), ?_⟩
  have hD : Nat.lcmUpto m ^ a = Nat.lcmUpto m ^ (a - i) * Nat.lcmUpto m ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hf : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  simp only [logarithmicTerm, clearedLog, momentScale, hq, hD, Nat.cast_mul, Nat.cast_pow, mul_pow]
  simp only [map_mul, map_pow]
  rw [← map_pow, ← map_pow]
  have hc : (i.factorial : ℚ) * (q : ℚ) * ((Nat.lcmUpto m : ℚ) ^ (a - i) *
      (Nat.lcmUpto m : ℚ) ^ i) * (i.factorial : ℚ)⁻¹ =
      (q : ℚ) * (Nat.lcmUpto m : ℚ) ^ (a - i) * (Nat.lcmUpto m : ℚ) ^ i := by field_simp
  calc
    _ = C ((i.factorial : ℚ) * (q : ℚ) * ((Nat.lcmUpto m : ℚ) ^ (a - i) *
        (Nat.lcmUpto m : ℚ) ^ i) * (i.factorial : ℚ)⁻¹) * ((-log ℚ) ^ i * (1 + X) ^ j) := by
      simp only [map_mul, map_pow]
      ring
    _ = _ := by rw [hc]; simp only [map_mul, map_pow]; ring

/-- Integer coefficient of the cleared logarithmic term, for the exact
vanishing equations in the rational-function construction. -/
noncomputable def momentEntry (a m k i j : ℕ) : ℤ :=
  ((momentScale a m : ℚ) * coeff k (logarithmicTerm i j)).num

theorem cast_momentEntry {a m k i j : ℕ} (hi : i ≤ a) (hk : k ≤ m) :
    (momentEntry a m k i j : ℚ) = (momentScale a m : ℚ) * coeff k (logarithmicTerm i j) := by
  have hm : (momentScale a m : ℚ) * coeff k (logarithmicTerm i j) ∈ integers := by
    obtain ⟨b, hb⟩ := scaled_logarithmicTerm_eq (m := m) (j := j) hi
    rw [← coeff_C_mul, hb, coeff_C_mul]
    apply integers.mul_mem (natCast_mem_integers b)
    apply coeff_mul_mem_integers _ _ hk
    · exact fun l hl ↦ coeff_pow_mem_integers (coeff_clearedLog_mem_integers m) i l hl
    · intro l _
      rw [coeff_one_add_X_pow]
      exact natCast_mem_integers _
  obtain ⟨b, hb⟩ := RingHom.mem_range.mp hm
  unfold momentEntry
  rw [← hb]
  simp

private theorem abs_coeff_mul_le {f g : PowerSeries ℚ} {m k : ℕ} {A B : ℚ}
    (hA : 0 ≤ A) (hf : ∀ l ≤ m, |coeff l f| ≤ A)
    (hg : ∀ l ≤ m, |coeff l g| ≤ B) (hk : k ≤ m) :
    |coeff k (f * g)| ≤ (k + 1 : ℚ) * A * B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ l ∈ Finset.range (k + 1), |coeff l f * coeff (k - l) g| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (k + 1), A * B := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul]
      exact mul_le_mul (hf l ((Finset.mem_range_succ_iff.mp hl).trans hk))
        (hg (k - l) ((Nat.sub_le ..).trans hk)) (abs_nonneg _) hA
    _ = _ := by simp; ring

private theorem abs_coeff_negLog_le_one (k : ℕ) : |coeff k (-log ℚ)| ≤ 1 := by
  rw [map_neg, abs_neg, coeff_log]
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, Algebra.algebraMap_self_apply, abs_div, abs_pow]
    have hk' : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    simp only [abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) k)]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)

private theorem abs_coeff_negLog_pow_le (m i k : ℕ) (hk : k ≤ m) :
    |coeff k ((-log ℚ) ^ i)| ≤ (m + 1 : ℚ) ^ i := by
  induction i generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    split <;> norm_num
  | succ i ih =>
    rw [pow_succ]
    have h := abs_coeff_mul_le (by positivity : 0 ≤ (m + 1 : ℚ) ^ i) ih
      (fun l _ ↦ abs_coeff_negLog_le_one l) hk
    rw [mul_one] at h
    rw [pow_succ, mul_comm ((m + 1 : ℚ) ^ i)]
    exact h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_succ hk) (by positivity))

theorem abs_coeff_logarithmicTerm_le {a m k i j n : ℕ}
    (hi : i ≤ a) (hk : k ≤ m) (hj : j ≤ n) :
    |coeff k (logarithmicTerm i j)| ≤ (m + 1 : ℚ) ^ (a + 1) * 2 ^ n := by
  have hpoly (l : ℕ) : |coeff l ((1 + X : PowerSeries ℚ) ^ j)| ≤ (2 : ℚ) ^ n := by
    rw [coeff_one_add_X_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.choose_le_two_pow j l).trans (Nat.pow_le_pow_right (by decide) hj)
  have hcoef := abs_coeff_mul_le (by positivity : 0 ≤ (m + 1 : ℚ) ^ i)
    (fun l hl ↦ abs_coeff_negLog_pow_le m i l hl) (fun l _ ↦ hpoly l) hk
  have hfac₀ : (0 : ℚ) < i.factorial := by exact_mod_cast i.factorial_pos
  have hfac₁ : (1 : ℚ) ≤ i.factorial := by exact_mod_cast i.factorial_pos
  have hfac : (i.factorial : ℚ)⁻¹ ≤ 1 :=
    (inv_le_one₀ hfac₀).2 hfac₁
  rw [logarithmicTerm, mul_assoc, coeff_C_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hfac₀.le)]
  calc
    _ ≤ 1 * ((k + 1 : ℚ) * (m + 1 : ℚ) ^ i * 2 ^ n) :=
      mul_le_mul hfac hcoef (abs_nonneg _) zero_le_one
    _ ≤ (m + 1 : ℚ) ^ (i + 1) * 2 ^ n := by
      rw [one_mul, pow_succ, mul_comm ((m + 1 : ℚ) ^ i) (m + 1 : ℚ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_succ hk) (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℚ) m] :
        (1 : ℚ) ≤ m + 1) (Nat.succ_le_succ hi))
      (by positivity)

theorem abs_momentEntry_le {a m k i j n : ℕ} (hi : i ≤ a) (hk : k ≤ m) (hj : j ≤ n) :
    |momentEntry a m k i j| ≤ (momentScale a m * (m + 1) ^ (a + 1) * 2 ^ n : ℕ) := by
  have h := abs_coeff_logarithmicTerm_le hi hk hj
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) (momentScale a m))
  have he : |(momentEntry a m k i j : ℚ)| =
      (momentScale a m : ℚ) * |coeff k (logarithmicTerm i j)| := by
    rw [cast_momentEntry hi hk, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (momentScale a m))]
  exact_mod_cast (show |(momentEntry a m k i j : ℚ)| ≤
    (momentScale a m : ℚ) * (m + 1 : ℚ) ^ (a + 1) * 2 ^ n by
      rw [he]
      simpa only [mul_assoc] using hb)

end EvenBeta
