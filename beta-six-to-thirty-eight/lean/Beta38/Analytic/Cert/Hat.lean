module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Hat.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Mathlib

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real Finset MeasureTheory intervalIntegral

def hat (t : ℝ) : ℝ := max 0 (1 - |t|)

lemma hat_continuous : Continuous hat := by unfold hat; fun_prop

lemma hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_left _ _

lemma hat_zero {t : ℝ} (h : 1 ≤ |t|) : hat t = 0 := by unfold hat; rw [max_eq_left]; linarith

lemma hat_pos_lin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hat t = 1 - t := by
  unfold hat; rw [abs_of_nonneg h0, max_eq_right]; linarith

lemma hat_neg_lin {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 0) : hat t = 1 + t := by
  unfold hat; rw [abs_of_nonpos h1, max_eq_right]; linarith; linarith

theorem hat_sum_two (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ N) (v : ℕ → ℝ) :
    ∃ k : ℕ, ∃ u : ℝ, k + 1 ≤ N ∧ 0 ≤ u ∧ u ≤ 1 ∧ t = k + u ∧
      ∑ j ∈ range (N + 1), hat (t - j) * v j = (1 - u) * v k + u * v (k + 1) := by
  set k := min ⌊t⌋₊ (N - 1) with hk
  have hkN : k + 1 ≤ N := by omega
  have hk_le : (k : ℝ) ≤ t := by
    have : (k : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le ht0)
  have hk_ge : t ≤ k + 1 := by
    rcases le_total ⌊t⌋₊ (N - 1) with h | h
    · have : k = ⌊t⌋₊ := min_eq_left h
      rw [this]; exact (Nat.lt_floor_add_one t).le
    · have : k = N - 1 := min_eq_right h
      have : ((k + 1 : ℕ) : ℝ) = N := by rw [this]; exact_mod_cast Nat.sub_add_cancel hN
      push_cast at this; linarith
  refine ⟨k, t - k, hkN, by linarith, by linarith, by ring, ?_⟩
  rw [sum_eq_add_of_mem k (k + 1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega)]
  · rw [hat_pos_lin (by linarith) (by linarith), hat_neg_lin (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · intro c _ hc
    rw [hat_zero, zero_mul]
    rcases lt_or_gt_of_ne hc.1 with h | h
    · have : (c : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 2 ≤ c := by
        have : k + 2 ≤ c := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith

lemma hat_partition (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ N) :
    ∑ j ∈ range (N + 1), hat (t - j) = 1 := by
  obtain ⟨k, u, -, -, -, -, h⟩ := hat_sum_two N hN ht0 htN (fun _ => 1)
  simp only [mul_one] at h; rw [h]; ring

lemma hat_first_moment (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ N) :
    ∑ j ∈ range (N + 1), hat (t - j) * j = t := by
  obtain ⟨k, u, -, -, -, ht, h⟩ := hat_sum_two N hN ht0 htN (fun j => j)
  rw [h, ht]; push_cast; ring

lemma hat_int_01 : ∫ x in (0 : ℝ)..1, hat x = 1 / 2 := by
  rw [intervalIntegral.integral_congr (g := fun x => 1 - x) (fun x hx => by
    rw [Set.uIcc_of_le (by norm_num)] at hx; exact hat_pos_lin hx.1 hx.2)]
  rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  norm_num

lemma hat_int_m10 : ∫ x in (-1 : ℝ)..0, hat x = 1 / 2 := by
  rw [intervalIntegral.integral_congr (g := fun x => 1 + x) (fun x hx => by
    rw [Set.uIcc_of_le (by norm_num)] at hx; exact hat_neg_lin hx.1 hx.2)]
  rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun x => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  norm_num

lemma hat_int_right {b : ℝ} (hb : 1 ≤ b) : ∫ x in (1 : ℝ)..b, hat x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
    rw [Set.uIcc_of_le hb] at hx; exact hat_zero (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1))]
  simp

lemma hat_int_left {a : ℝ} (ha : a ≤ -1) : ∫ x in a..(-1 : ℝ), hat x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
    rw [Set.uIcc_of_le ha] at hx
    exact hat_zero (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]))]
  simp

lemma hat_ii (a b : ℝ) : IntervalIntegrable hat volume a b := hat_continuous.intervalIntegrable a b

theorem hat_integral (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j ≤ N) :
    ∫ x in (-(j : ℝ))..((N : ℝ) - j), hat x = if j = 0 ∨ j = N then 1 / 2 else 1 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  split_ifs with h
  · rcases h with h | h
    · subst h
      simp only [Nat.cast_zero, neg_zero, sub_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hat_ii 0 1) (hat_ii 1 N), hat_int_01,
        hat_int_right hN']; ring
    · subst h
      simp only [sub_self]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hat_ii _ (-1)) (hat_ii (-1) 0), hat_int_m10,
        hat_int_left (by linarith)]; ring
  · push Not at h
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h.1
    have hj2 : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hat_ii _ (-1)) (hat_ii (-1) (N - j)),
      ← intervalIntegral.integral_add_adjacent_intervals (hat_ii (-1) 0) (hat_ii 0 (N - j)),
      ← intervalIntegral.integral_add_adjacent_intervals (hat_ii 0 1) (hat_ii 1 (N - j)),
      hat_int_left (by linarith), hat_int_m10, hat_int_01, hat_int_right (by linarith)]
    ring

theorem hat_integral_scaled (N : ℕ) (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) (j : ℕ) (hj : j ≤ N) :
    ∫ s in (0 : ℝ)..C, hat ((N / C) * s - j) = C / N * (if j = 0 ∨ j = N then 1 / 2 else 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [intervalIntegral.integral_comp_mul_sub hat (by positivity : (N : ℝ) / C ≠ 0)]
  have e1 : (N : ℝ) / C * 0 - j = -(j : ℝ) := by ring
  have e2 : (N : ℝ) / C * C - j = (N : ℝ) - j := by field_simp
  rw [e1, e2, hat_integral N hN j hj, smul_eq_mul, inv_div]

end Beta38.Analytic.CE
