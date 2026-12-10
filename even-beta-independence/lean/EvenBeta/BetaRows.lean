module

public import EvenBeta.IntegerRowBounds
public import EvenBeta.WeakRankConstruction
public import EvenBeta.MainReduction

@[expose] public section

/-! Substitute the even beta coordinates into the integer rows,
padding with zeros up to the final cutoff. -/

namespace EvenBeta

/-- The evaluation-point embedding for any cutoff containing the
pole and derivative orders. -/
def betaEmbedding (d s : ℕ) (i : Fin (d + 1)) (j : Fin (s / 2 + 1)) : ℤ :=
  if i = 0 then (if j = 0 then 1 else 0)
  else if i.val = 2 * j.val then -(2 : ℤ) ^ (i.val + 1) else 0

private theorem abs_betaEmbedding_le (d s : ℕ) (i : Fin (d + 1)) (j : Fin (s / 2 + 1)) :
    |(betaEmbedding d s i j : ℝ)| ≤ (2 : ℝ) ^ (d + 1) := by
  unfold betaEmbedding
  split
  · split
    · simpa only [Int.cast_one, abs_one] using
        (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)) (n := d + 1))
    · simpa only [Int.cast_zero, abs_zero] using
        (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (d + 1))
  · split
    · push_cast
      rw [abs_neg, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
    · simpa only [Int.cast_zero, abs_zero] using
        (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (d + 1))

theorem betaEmbedding_apply_betaTarget {d s : ℕ} (hd : d ≤ s) (i : Fin (d + 1)) :
    (∑ j : Fin (s / 2 + 1), (betaEmbedding d s i j : ℝ) * betaTarget s j) =
      reflectedSolution i.val (-1) := by
  by_cases hi : i = 0
  · subst i
    rw [Finset.sum_eq_single (0 : Fin (s / 2 + 1))]
    · simp [betaEmbedding, reflectedSolution]
    · intro j _ hj
      simp [betaEmbedding, hj]
    · simp
  · have hip : 0 < i.val := by
      by_contra h
      exact hi (Fin.ext (by simpa using h))
    rcases Nat.even_or_odd i.val with hev | hod
    · obtain ⟨v, hv⟩ := hev
      let j : Fin (s / 2 + 1) := ⟨v, by have := i.isLt; omega⟩
      have hj : i.val = 2 * j.val := by dsimp [j]; omega
      rw [Finset.sum_eq_single j]
      · have hjp : j.val ≠ 0 := by omega
        have htwo : 2 ≤ i.val := by omega
        have hs : reflectedSolution i.val = reflectedPhi i.val := by
          obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
          rw [hu]
          rfl
        rw [hs, reflectedPhi_neg_one_eq_reflectedAtNegOne htwo,
          reflectedAtNegOne_even (by exact ⟨v, hv⟩), betaEmbedding, ite_eq_right hi,
          ite_eq_left hj, betaTarget, ite_eq_right hjp, ← hj]
        push_cast
        ring
      · intro k _ hk
        have hkv : i.val ≠ 2 * k.val := by
          intro he
          exact hk (Fin.ext (by omega))
        simp [betaEmbedding, hi, hkv]
      · simp
    · have hodd : reflectedSolution i.val (-1) = 0 := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
        by_cases h : i.val = 1
        · rw [h]
          exact reflectedPhi_one_neg_one
        · have hs : reflectedSolution i.val = reflectedPhi i.val := by rw [hu]; rfl
          rw [hs, reflectedPhi_neg_one_eq_reflectedAtNegOne (by omega),
            reflectedAtNegOne_odd hod]
      rw [hodd]
      apply Finset.sum_eq_zero
      intro j _
      have hb : i.val ≠ 2 * j.val := by
        obtain ⟨v, hv⟩ := hod
        omega
      simp [betaEmbedding, hi, hb]

noncomputable def integerBetaRow {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p k s : ℕ) (j : Fin (s / 2 + 1)) : ℤ :=
  ∑ i : Fin (a + h + 1), integerRowCoeff (h := h) c M p i k * betaEmbedding (a + h) s i j

theorem integerBetaRow_value {a n h s : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (hs : a + h ≤ s) (M p k : ℕ) :
    (∑ j : Fin (s / 2 + 1), (integerBetaRow (h := h) c M p k s j : ℝ) * betaTarget s j) =
      (scaledDelta (a + h) k : ℝ) *
        PowerSeries.coeff k (analyticTaylor (-1) (reflectedRowValue (h := h) c M p)) := by
  simp only [integerBetaRow, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm, ← integerRow_value c M p k]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, ← Finset.mul_sum, betaEmbedding_apply_betaTarget hs]

theorem abs_integerBetaRow_le {a n h s : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M : ℕ) {p k : ℕ} (hp : p ≤ h) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ ij, |(c ij : ℝ)| ≤ L) (j : Fin (s / 2 + 1)) :
    |(integerBetaRow (h := h) c M p k s j : ℝ)| ≤
      (scaledDelta (a + h) k : ℝ) *
        (2 ^ (a + h + 2) * ((a + h + 1 : ℕ) : ℝ) ^ 2 *
          ((k : ℝ) + 1) ^ 2 * (h.factorial : ℝ) *
          ((a + h + 1 : ℕ) : ℝ) ^ h * ((n : ℝ) + 1)) *
        L * (2 : ℝ) ^ (M + n) := by
  let B : ℝ := (scaledDelta (a + h) k : ℝ) *
        (2 * (a + h + 1 : ℕ) * ((k : ℝ) + 1) ^ 2 *
          (h.factorial : ℝ) * ((a + h + 1 : ℕ) : ℝ) ^ h * ((n : ℝ) + 1)) *
        L * (2 : ℝ) ^ (M + n)
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  simp only [integerBetaRow, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ i : Fin (a + h + 1), |(integerRowCoeff (h := h) c M p i k : ℝ) *
        (betaEmbedding (a + h) s i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (a + h + 1), B * 2 ^ (a + h + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_integerRowCoeff_le (h := h) c M hp hL hc)
        (abs_betaEmbedding_le _ _ _ _) (abs_nonneg _) hBp
    _ = _ := by
      simp only [Fin.sum_const, nsmul_eq_mul, show a + h + 2 = (a + h + 1) + 1 by omega, pow_succ]
      dsimp [B]
      ring

theorem weak_rank_integerBetaRow {b n h M k m s : ℕ}
    (c : Fin b × Fin (n + 1) → ℤ) (hb : 0 < b) (hM : 0 < M) (hn : n ≤ M)
    (hc : polePolynomial c ⟨b - 1, by omega⟩ ≠ 0)
    (hz : ∀ l < m, laurentCoeff c l = 0)
    (hcount : 4 * M * (h + 1) + 2 * b * n + (h + b + 1) * (2 * (h + b)) <
      2 * (h + 1) * (k - (h + b)) + 2 * m)
    (x : Fin (s / 2 + 1) → ℚ)
    (hker : ∀ p ≤ h, ∀ l, 2 * M + 1 ≤ l → l < k →
      ∑ j : Fin (s / 2 + 1), (integerBetaRow (h := h) c M p l s j : ℚ) * x j = 0) :
    x 0 = 0 := by
  let y (i : Fin (b + h + 1)) := ∑ j, (betaEmbedding (b + h) s i j : ℚ) * x j
  have hyker (p : ℕ) (hp : p ≤ h) (l : ℕ) (hl : 2 * M + 1 ≤ l) (hk : l < k) :
      ∑ i : Fin (b + h + 1), rationalRow (h := h) c M p i l * y i = 0 := by
    have he := hker p hp l hl hk
    simp only [integerBetaRow, Int.cast_sum, Int.cast_mul, Finset.sum_mul] at he
    rw [Finset.sum_comm] at he
    simp only [cast_integerRowCoeff, mul_assoc, ← Finset.mul_sum] at he
    have hscale : (scaledDelta (b + h) l : ℚ) ≠ 0 := by
      exact_mod_cast (scaledDelta_pos (b + h) l).ne'
    exact (mul_eq_zero.mp he).resolve_left hscale
  have hy := weak_rank_of_order_count c hb hM hn hc hz hcount y hyker
  have hy₀ : y 0 = x 0 := by
    unfold y
    rw [Finset.sum_eq_single (0 : Fin (s / 2 + 1))]
    · simp [betaEmbedding]
    · intro j _ hj
      simp [betaEmbedding, hj]
    · simp
  rwa [hy₀] at hy

end EvenBeta
