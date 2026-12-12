module

public import ShiftedEvenBeta.Reduction
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

namespace ShiftedEvenBeta

open Real

/-- Half of the uniform pole order, divided by the starting index. -/
noncomputable def halfOrder (B : ℕ) : ℕ :=
  ⌈(oddTotientSum B : ℝ) * (9 + (40 / 9) * log (↑(2 * B - 1 : ℕ)))⌉₊

noncomputable def uniformOrder (m B : ℕ) : ℕ := 2 * halfOrder B * m

/-- The saddle point test of Section 2, specialized to r = 2. -/
noncomputable def saddle (m B a : ℕ) (u : ℝ) : ℝ :=
  ((u + 10) / u) ^ (m * oddTotientSum B) * ((u + 4) / (u + 6)) ^ a

theorem count_le_grid (B : ℕ) : B ≤ oddTotientSum B := by
  let J := (Finset.Icc 1 (2 * B - 1)).filter Odd
  let f (i : ℕ) := 2 * i + 1
  have h : (Finset.range B).image f ⊆ J := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ⟨j, rfl⟩⟩
    rw [Finset.mem_range] at hj
    unfold f
    omega
  have hi : Function.Injective f := by
    intro x y he
    unfold f at he
    omega
  have hc := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ hi, Finset.card_range] at hc
  calc
    B ≤ J.card := hc
    _ = ∑ _i ∈ J, 1 := by simp
    _ ≤ oddTotientSum B := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.totient_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1

theorem uniformOrder_lower (m B : ℕ) :
    (m : ℝ) * (oddTotientSum B : ℝ) * (18 + (80/9) * log (↑(2*B-1 : ℕ))) ≤
      (uniformOrder m B : ℝ) := by
  unfold uniformOrder halfOrder
  push_cast
  have h := Nat.le_ceil ((oddTotientSum B : ℝ) * (9 + (40/9) * log (↑(2*B-1 : ℕ))))
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]

theorem uniformOrder_ge (m B : ℕ) : 18 * (m * oddTotientSum B) ≤ uniformOrder m B := by
  have h : (18 : ℝ) * ((m : ℝ) * oddTotientSum B) ≤ uniformOrder m B := by
    apply le_trans _ (uniformOrder_lower m B)
    have he := mul_nonneg (show (0:ℝ) ≤ (m : ℝ) * oddTotientSum B by positivity)
      (log_natCast_nonneg (2*B-1))
    linarith only [he]
  exact_mod_cast h

theorem uniform_saddle {m B : ℕ} (hm : Odd m) (hB : 0 < B) :
    saddle m B (uniformOrder m B) (1/100) < 1 := by
  have h : 0 < m * oddTotientSum B := Nat.mul_pos hm.pos (hB.trans_le (count_le_grid B))
  have hp : (1001 : ℝ) * (401/601)^18 < 1 := by norm_num
  have hl := pow_lt_one₀ (show (0:ℝ) ≤ 1001 * (401/601)^18 by positivity) hp h.ne'
  rw [mul_pow, ← pow_mul] at hl
  have ht := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 401/601 by norm_num)
    (show (401/601 : ℝ) ≤ 1 by norm_num) (uniformOrder_ge m B)
  have he : saddle m B (uniformOrder m B) (1/100) =
      (1001 : ℝ)^(m * oddTotientSum B) * (401/601 : ℝ)^(uniformOrder m B) := by
    norm_num [saddle]
  rw [he]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hl

theorem uniformOrder_even (m B : ℕ) : Even (uniformOrder m B) := by
  simp [uniformOrder]

theorem uniform_endpoint (m B : ℕ) :
    uniformOrder m B + m - 1 = multiplier B * m - 1 := by
  change 2 * halfOrder B * m + m - 1 = (1 + 2 * halfOrder B) * m - 1
  rw [add_mul, one_mul, add_comm m]

end ShiftedEvenBeta
