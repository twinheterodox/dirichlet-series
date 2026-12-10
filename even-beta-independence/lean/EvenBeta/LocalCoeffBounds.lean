module

public import EvenBeta.LocalSolution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! A coefficientwise bound for the local solution. After removing the
diagonal factor, each row beyond the first is obtained by averaging the
earlier coefficients of its predecessor. The first integration uses just
the constant term of the initial row. -/

namespace EvenBeta

private theorem abs_etaNumerator_le (j : ℕ) : |(etaNumerator j : ℚ)| ≤ (4 : ℚ)^j := by
  simp only [etaNumerator, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) _)]
  exact_mod_cast Nat.centralBinom_le_four_pow j

private theorem abs_firstLinkCoeff_le (k : ℕ) :
    |(firstLinkNumerator k : ℚ) / (4 : ℚ)^k| ≤ (k + 1 : ℚ) := by
  have hpow : 0 < (4 : ℚ)^k := by positivity
  rw [abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
  simp only [firstLinkNumerator, Int.cast_neg, abs_neg, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), |(etaNumerator j : ℚ) * 2 ^ (k - j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (k + 1), (4 : ℚ) ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      have h : j ≤ k := Finset.mem_range_succ_iff.mp hj
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℚ) ^ (k - j)),
        show (4 : ℚ) ^ k = 4 ^ j * 4 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le h]]
      exact mul_le_mul (abs_etaNumerator_le j) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

private theorem geometricCoeff (k : ℕ) : (geometricNumerator k : ℚ) / (4 : ℚ)^k = 1 := by
  unfold geometricNumerator
  simp

private theorem abs_initialCoeff_le (row col k : ℕ) : |initialCoeff row col k| ≤ 1 := by
  unfold initialCoeff
  split <;> norm_num

private theorem abs_integrate_firstLink_initial_le (col k : ℕ) :
    |integrateSeries firstLinkNumerator (initialCoeff 0 col) k| ≤ 1 := by
  cases k with
  | zero => simp [integrateSeries]
  | succ k =>
    have hp : 0 < (k + 1 : ℚ) := by positivity
    unfold integrateSeries
    rw [abs_div, Nat.cast_add_one, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    rw [Finset.sum_eq_single 0]
    · rw [abs_mul, Nat.add_sub_cancel, Nat.sub_zero]
      exact (mul_le_mul (abs_firstLinkCoeff_le k) (abs_initialCoeff_le 0 col 0)
        (abs_nonneg _) hp.le).trans_eq (mul_one _)
    · intro j _ hj
      simp [initialCoeff, hj]
    · simp

private theorem abs_integrate_geometric_le (f : ℕ → ℚ) (hf : ∀ j, |f j| ≤ 1) (k : ℕ) :
    |integrateSeries geometricNumerator f k| ≤ 1 := by
  cases k with
  | zero => simp [integrateSeries]
  | succ k =>
    have hp : 0 < (k + 1 : ℚ) := by positivity
    simp only [integrateSeries, geometricCoeff, one_mul, abs_div, Nat.cast_succ, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), |f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (k + 1), (1 : ℚ) :=
        Finset.sum_le_sum fun j _ ↦ hf j
      _ = _ := by simp

theorem abs_gaugedCoeff_le (col row k : ℕ) : |gaugedCoeff col row k| ≤ 1 := by
  induction row generalizing k with
  | zero => exact abs_initialCoeff_le 0 col k
  | succ row ih =>
    by_cases hk : k = 0
    · subst k
      simpa only [gaugedCoeff, integrateSeries, Finset.range_zero, Finset.sum_empty, zero_div,
        add_zero] using abs_initialCoeff_le (row + 1) col 0
    · simp only [gaugedCoeff, initialCoeff, hk, and_false, ite_false, zero_add]
      cases row with
      | zero => simpa only [ite_true, gaugedCoeff] using abs_integrate_firstLink_initial_le col k
      | succ row =>
        simp only [Nat.succ_ne_zero, ite_false]
        exact abs_integrate_geometric_le _ ih k

/-- All normalized local coefficients grow at most linearly in degree.
The bound is uniform in the indices of the matrix entry. -/
theorem abs_fundamentalCoeff_le (row col k : ℕ) :
    |fundamentalCoeff row col k| ≤ (k + 1 : ℚ) := by
  unfold fundamentalCoeff
  split
  · exact (abs_gaugedCoeff_le col row k).trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  · calc
      _ ≤ ∑ j ∈ Finset.range (k + 1),
          |((etaNumerator (k - j) : ℚ) / (4 : ℚ) ^ (k - j)) * gaugedCoeff col row j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (k + 1), (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro j _
        have hp : 0 < (4 : ℚ) ^ (k - j) := by positivity
        have he : |(etaNumerator (k - j) : ℚ) / (4 : ℚ) ^ (k - j)| ≤ 1 := by
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
          exact abs_etaNumerator_le _
        rw [abs_mul]
        exact (mul_le_mul he (abs_gaugedCoeff_le col row j) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      _ = _ := by simp

end EvenBeta
