module

public import AsymptoticBeta.Reflection

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

variable {T : Finset ℚ} {k s : ℕ} {c : ℝ}

theorem numerator_le (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    |numerator T k (y+k)| ≤ (y + ↑(2*k:ℕ)) ^ (2*k*T.card) := by
  rw [numerator, add_sub_cancel_right]
  have ht (t : ℚ) (h : t ∈ T) : 0 < (t:ℝ) ∧ (t:ℝ) < 1 := by exact_mod_cast hT t h
  have hp (t : ℚ) (h : t ∈ T) : 0 < block (2*k) (y+t) := block_pos _ (add_pos hy (ht t h).1)
  rw [abs_of_pos (prod_pos hp), pow_mul, ← prod_const]
  exact prod_le_prod₀ (fun t h ↦ (hp t h).le)
    (fun t h ↦ block_upper hy (ht t h).1 (ht t h).2.le)

def majorant (n h s : ℕ) (c b : ℝ) : ℝ :=
  |c| * (n:ℝ)^(n*h) / (b * n.factorial)^s

theorem majorant_nonneg (n h s : ℕ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    0 ≤ majorant n h s c b := by unfold majorant; positivity

/-- A size estimate that reserves e powers of 1 + y/n for tail decay. -/
theorem kernel_estimate (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hk : 0 < k)
    {y b : ℝ} (hb : 0 < b) (hby : b ≤ y) {d e : ℕ}
    (hd : 2*k*T.card + d + e ≤ 2*k*s) :
    |kernel T s k c (y+k)| * (y + ↑(2*k:ℕ))^d * (1 + y / ↑(2*k:ℕ))^e ≤
      majorant (2*k) T.card s c b * (↑(2*k:ℕ):ℝ)^d := by
  let n := 2*k
  let u : ℝ := 1 + y/n
  have hn : 0 < n := by unfold n; omega
  have hy := hb.trans_le hby
  have hu : 1 ≤ u := by unfold u; simp; positivity
  have he : y + (n:ℝ) = n*u := by unfold u; field_simp; ring
  have hden : 0 < block (n+1) y := block_pos _ hy
  have hl : b * (n.factorial:ℝ) * u^n ≤ block (n+1) y := by
    refine le_trans ?_ (block_lower hn hy)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hby (by positivity)) (by positivity)
  rw [kernel, add_sub_cancel_right, abs_div, abs_mul, abs_pow, abs_of_pos hden]
  change |c| * |numerator T k (y+k)| / block (n+1) y ^ s * (y+n)^d * u^e ≤
    majorant n T.card s c b * (n:ℝ)^d
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, majorant, div_mul_eq_mul_div,
    div_le_div_iff₀ (pow_pos hden _) (by positivity)]
  have hnum := numerator_le hT k hy
  change |numerator T k (y+k)| ≤ (y+n)^(n*T.card) at hnum
  rw [he] at hnum ⊢
  have hu' : 0 < u := by linarith
  calc
    _ ≤ |c| * ((n:ℝ)*u)^(n*T.card) * (↑n*u)^d * u^e * (b * n.factorial)^s := by
      gcongr
    _ = |c| * (n:ℝ)^(n*T.card) * n^d * ((b * n.factorial)^s * u^(n*T.card+d+e)) := by
      rw [mul_pow, mul_pow (n:ℝ), pow_add, pow_add]; ring
    _ ≤ |c| * (n:ℝ)^(n*T.card) * n^d * ((b * n.factorial)^s * u^(n*s)) := by
      gcongr
    _ ≤ _ := by
      rw [pow_mul u, ← mul_pow]
      gcongr

end AsymptoticBeta
