module

public import ShiftedEvenBeta.Criterion

@[expose] public section

namespace ShiftedEvenBeta

namespace Certificates

def scale : ℕ := 10^12
def num : ℕ := 27182818286
def den : ℕ := 10^10

/-- Clear the denominators in the two tests before computing powers. -/
def saddleL (m B a t : ℕ) : ℕ :=
  (t + 10 * scale)^(m * oddTotientSum B) * (t + 4 * scale)^a

def saddleR (m B a t : ℕ) : ℕ :=
  t^(m * oddTotientSum B) * (t + 6 * scale)^a

def rateL (m B a t : ℕ) : ℕ :=
  num^(m-1) * (normalizer B)^m * (t + 10*scale)^(5*(m*oddTotientSum B)) * (4*num)^a

def rateR (m B a : ℕ) : ℕ :=
  den^(m-1) * scale^(5*(m*oddTotientSum B)) * (27*den)^a

theorem exp_lt : Real.exp 1 < (num : ℝ) / den := by
  exact Real.exp_one_lt_d9.trans_le (by norm_num [num, den])

theorem saddle_check {m B a t : ℕ} (ht : 0 < t) (h : saddleL m B a t < saddleR m B a t) :
    saddle m B a ((t : ℝ)/scale) < 1 := by
  have hv : (0 : ℝ) < scale := by norm_num [scale]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hi : ((t : ℝ)/scale + 10) / ((t : ℝ)/scale) =
      ((t : ℝ) + 10 * scale) / t := by field_simp
  have hj : ((t : ℝ)/scale + 4) / ((t : ℝ)/scale + 6) =
      ((t : ℝ) + 4 * scale) / ((t : ℝ) + 6 * scale) := by field_simp
  rw [saddle, hi, hj, div_pow, div_pow, div_mul_div_comm, div_lt_one (by positivity)]
  unfold saddleL saddleR at h
  exact_mod_cast h

theorem rate_check {m B a t : ℕ} (h : rateL m B a t < rateR m B a) :
    rate m B a (normalizer B) ((num : ℝ)/den) ((t : ℝ)/scale) < 1 := by
  have hv : (0 : ℝ) < scale := by norm_num [scale]
  have hd : (0 : ℝ) < den := by norm_num [den]
  have hi : (t : ℝ)/scale + 10 = ((t : ℝ) + 10 * scale) / scale := by field_simp
  have hj : 4 * ((num : ℝ) / den) / 27 = (4 * (num : ℝ)) / (27 * den) := by
    field_simp
  rw [rate, hi, hj, div_pow, div_pow, div_pow, div_mul_eq_mul_div, div_mul_div_comm,
    div_mul_div_comm, div_lt_one (by positivity)]
  unfold rateL rateR at h
  exact_mod_cast h

end Certificates

end ShiftedEvenBeta
