module

public import ShiftedEvenBeta.TailBound

@[expose] public section

namespace ShiftedEvenBeta

open Finset Filter
open scoped Topology

/-- A single inverse-square bound works for every cutoff of the row. -/
theorem gridDecay : GridDecay := by
  intro m B a b J u e hm hB _ hdeg hu he hf hU hb hbB hJ z
  obtain ⟨q, hq, hq', htail⟩ := tail_bound hm hB hdeg hu he hf hU hb.pos hJ z
  let g (l : ℕ) := (b:ℝ)^2 * (1 / ((l:ℝ)+1)^2)
  have hgp (l : ℕ) : 0 ≤ g l := by unfold g; positivity
  have hg : Summable g := by
    let f (l : ℕ) := 1 / (l:ℝ)^2
    have hs : Summable f := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    have hh := ((summable_nat_add_iff (f := f) 1).mpr hs).mul_left ((b:ℝ)^2)
    simpa only [g, f, Nat.cast_add, Nat.cast_one] using hh
  refine ⟨fun n ↦ q^n * ∑' l, g l, ?_, ?_⟩
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (∑' l, g l)
  filter_upwards [htail] with n h
  intro _ c hc N
  have hb₀ := hb.pos
  have hbq : (0:ℚ) < b := Nat.cast_pos.mpr hb₀
  have hbr : (0:ℝ) < b := Nat.cast_pos.mpr hb₀
  have ht (l : ℕ) :
      |(clearing (a+m-1) n:ℝ) * gridTerm m b c l| ≤ q^n * g l := by
    by_cases hl : l < 2*n*b
    · rw [gridTerm_initial_zero hm hb hbB hc hl, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (hgp _)
    have hy : 4*(n:ℚ) + 1/b ≤ gridPoint b l := by
      rw [gridPoint, le_div_iff₀ hbq, add_mul, div_mul_cancel₀ _ hbq.ne']
      have h₁ : 2*(n:ℚ)*b ≤ l := by exact_mod_cast not_lt.mp hl
      linarith only [h₁]
    have hp := h c hc _ hy
    have hx : (0:ℝ) < gridPoint b l := by unfold gridPoint; push_cast; positivity
    have hle : (l:ℝ)+1 ≤ (gridPoint b l:ℝ)*b := by
      unfold gridPoint
      push_cast
      rw [div_mul_cancel₀ _ hbr.ne']
      linarith [Nat.cast_nonneg (α := ℝ) l]
    rw [abs_mul, Nat.abs_cast, gridTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    apply ((le_div_iff₀ (pow_pos hx 2)).mpr hp).trans
    unfold g
    rw [div_eq_mul_one_div (q^n), ← mul_assoc, ← mul_div_assoc, mul_one]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow] at hh
    convert mul_le_mul_of_nonneg_left hh (pow_nonneg hq.le n) using 1
    ring
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ ht i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun i _ ↦ hgp i)) (pow_nonneg hq.le n)

/-- With decay and arithmetic established, only the finite seed is required. -/
theorem forms_of_seed (h : SeedConstruction) : FormsConstruction :=
  forms_of_seed_and_decay h gridDecay

end ShiftedEvenBeta
