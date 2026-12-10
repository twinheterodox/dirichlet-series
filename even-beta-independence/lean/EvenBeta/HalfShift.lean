module

public import EvenBeta.Basic

@[expose] public section

/-! The values at the evaluation point in Section 3.2. -/

namespace EvenBeta

noncomputable def phiAtNegOne (s : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / ((m : ℝ) + 1 / 2) ^ s

noncomputable def reflectedAtNegOne (s : ℕ) : ℝ :=
  (-1) * phiAtNegOne s - (-1 : ℝ) ^ s * phiAtNegOne s

theorem phiAtNegOne_eq (s : ℕ) : phiAtNegOne s = (2 : ℝ) ^ s * beta s := by
  rw [phiAtNegOne, beta, ← tsum_mul_left]
  congr 1
  funext m
  have h : (2 * (m : ℝ) + 1) = 2 * ((m : ℝ) + 1 / 2) := by ring
  rw [h, mul_pow]
  have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hm : ((m : ℝ) + 1 / 2) ^ s ≠ 0 := by positivity
  field_simp

theorem reflectedAtNegOne_eq (s : ℕ) :
    reflectedAtNegOne s = -(1 + (-1 : ℝ) ^ s) * (2 : ℝ) ^ s * beta s := by
  rw [reflectedAtNegOne, phiAtNegOne_eq]
  ring

theorem reflectedAtNegOne_odd {s : ℕ} (hs : Odd s) : reflectedAtNegOne s = 0 := by
  rw [reflectedAtNegOne_eq, hs.neg_one_pow]
  ring

theorem reflectedAtNegOne_even {s : ℕ} (hs : Even s) :
    reflectedAtNegOne s = -(2 : ℝ) ^ (s + 1) * beta s := by
  rw [reflectedAtNegOne_eq, hs.neg_one_pow, pow_succ]
  ring

end EvenBeta
