module

public import EvenBetaCounts.KernelIntegral

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory Finset Polynomial
open scoped Topology

noncomputable section

variable {S : ℕ}

private theorem alternating_pairs (f : ℕ → ℝ) (b : ℕ) :
    ∑ k ∈ range (2*b), (-1 : ℝ)^k * f k =
      ∑ j ∈ range b, (f (2*j) - f (2*j+1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      pow_succ, pow_mul]
    norm_num
    ring

theorem rowConstant_one_eq_sum (c : Pole 1 → Fin S → ℚ) (b : ℕ) :
    (rowConstant b c : ℝ) =
      -∑ k ∈ range (2*b), (-1 : ℝ)^k * polePartAt (c 1) (oddGridDistance b k) := by
  rw [alternating_pairs, rowConstant, packetConstant, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, range_zero, sum_empty, mul_zero,
    sum_const_zero, zero_add, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_sub, Rat.cast_div, Rat.cast_one, polePartAt,
    ← sum_sub_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold oddGridDistance
  push_cast
  rw [show 2 * (2 * (k : ℝ)) + 1 = 4*k + 1 by ring,
      show 2 * (2 * (k : ℝ) + 1) + 1 = 4*k + 3 by ring]
  simp only [div_pow, div_div_eq_mul_div]
  ring

def gridKernel (b : ℕ) (y : ℝ) : ℂ :=
  ∑ k ∈ range (2*b), (-1 : ℂ)^k * (verticalLine (gridShift b k) y)⁻¹

theorem midpoint_gridKernel_lineLimit {B r b : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    {W : Polynomial ℚ} {c : Pole 1 → Fin S → ℚ} (hc : IsPoleExpansion B r S 1 W c) :
    LineLimit (fun y ↦ (midpointValue c y * gridKernel b y).re)
      (2 * Real.pi * (rowConstant b c : ℝ)) := by
  refine (LineLimit.sum (range (2*b)) fun k hk ↦
    (midpoint_grid_lineLimit hb hbB (mem_range.mp hk) hc).const_mul ((-1 : ℝ)^k)).congr ?_ ?_
  · intro y
    rw [gridKernel, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, show (-1 : ℂ)^k = (((-1 : ℝ)^k : ℝ) : ℂ) by simp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [rowConstant_one_eq_sum, mul_neg, ← neg_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

private theorem inverse_line_pair {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (verticalLine a y)⁻¹ - (verticalLine (-a) y)⁻¹ =
      ((2 * a / (y^2 + a^2) : ℝ) : ℂ) := by
  have hp := line_ne_zero ha.ne' y
  have hn := line_ne_zero (neg_ne_zero.mpr ha.ne') y
  have hq : ((y^2 + a^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div]
  field_simp
  simp only [verticalLine, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]

private theorem gridKernel_pair {b j : ℕ} (hj : j < b) (y : ℝ) :
    (-1 : ℂ)^(b-1-j) * (verticalLine (gridShift b (b-1-j)) y)⁻¹ +
      (-1 : ℂ)^(b+j) * (verticalLine (gridShift b (b+j)) y)⁻¹ =
      -((( -2 : ℝ) * (-1)^(b-1-j) * (oddGridDistance b j : ℝ) /
        (y^2 + (oddGridDistance b j : ℝ)^2) : ℝ) : ℂ) := by
  have hb : 0 < b := by omega
  have h₁ : gridShift b (b-1-j) = (oddGridDistance b j : ℝ) := by
    unfold gridShift oddGridDistance
    push_cast [Nat.cast_sub (by omega : j ≤ b-1), Nat.cast_sub (by omega : 1 ≤ b)]
    field_simp
    ring
  have h₂ : gridShift b (b+j) = -(oddGridDistance b j : ℝ) := by
    unfold gridShift oddGridDistance
    push_cast
    field_simp
    ring
  have hs : (-1 : ℂ)^(b+j) = -(-1 : ℂ)^(b-1-j) := by
    conv_lhs => rw [show b+j = b-1-j + (2*j+1) by omega, pow_add, pow_succ, pow_mul]
    norm_num
  rw [h₁, h₂, hs, neg_mul, ← sub_eq_add_neg, ← mul_sub, inverse_line_pair (oddGridDistance_pos hb j)]
  push_cast
  ring

theorem gridKernel_eq {B b : ℕ} (hb : 0 < b) (hbB : b ≤ B) (y : ℝ) :
    gridKernel b y = -(((kernelNumerator B b).eval₂ (Int.castRingHom ℝ) (y^2) /
      (kernelDenominator B).eval₂ (Int.castRingHom ℝ) (y^2) : ℝ) : ℂ) := by
  rw [kernelNumerator_div_denominator hb hbB (sq_nonneg y), Complex.ofReal_sum, ← sum_neg_distrib,
    gridKernel, two_mul, sum_range_add,
    ← sum_range_reflect (fun k ↦ (-1 : ℂ)^k * (verticalLine (gridShift b k) y)⁻¹) b,
    ← sum_add_distrib]
  exact sum_congr rfl fun j hj ↦ gridKernel_pair (mem_range.mp hj) y

end

end EvenBetaCounts
