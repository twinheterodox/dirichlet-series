module

public import EvenBeta.DerivativeLaurent
public import EvenBeta.RowTaylor
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-! The positive and negative half-integer sums continue separately.
Removing their initial terms gives analytic functions near `-1`. -/

namespace EvenBeta

open scoped Polynomial

noncomputable def halfExponent (s j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) ^ s

noncomputable def halfPhiTail (s N : ℕ) (z : ℝ) : ℝ :=
  halfPhi s z - ∑ l ∈ Finset.range N, z ^ l / halfExponent s l

private theorem hasSum_halfPhiTail (s N : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun l : ℕ ↦ z ^ (l + N) / halfExponent s (l + N)) (halfPhiTail s N z) := by
  have he := hasSum_halfPhi s hz
  exact (hasSum_nat_add_iff' (f := fun l : ℕ ↦ z ^ l / halfExponent s l) N).2 he

private theorem analyticAt_halfPhiTail (s N : ℕ) {z : ℝ} (hz : z ≤ 0) :
    AnalyticAt ℝ (halfPhiTail s N) z := by
  apply (analyticAt_halfPhi s hz).sub
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (analyticAt_id.pow i).div analyticAt_const (by unfold halfExponent; positivity)

noncomputable def poleWeight {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (p : ℕ) (ij : Fin a × Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ p * ((ij.1.val + 1).ascFactorial p : ℝ) * (c ij : ℝ)

/-- Analytic continuation of the summands with positive arguments. -/
noncomputable def positiveTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p : ℕ)
    (z : ℝ) : ℝ :=
  ∑ ij, poleWeight c p ij * (z ^ (M + ij.2.val) * z⁻¹ *
      halfPhiTail (ij.1.val + p + 1) (M + ij.2.val) z⁻¹)

/-- Analytic continuation of the summands with negative arguments. -/
noncomputable def negativeTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p : ℕ)
    (z : ℝ) : ℝ :=
  ∑ ij, poleWeight c p ij * ((-1 : ℝ) ^ (ij.1.val + p + 1) * z ^ (M + ij.2.val) *
      halfPhiTail (ij.1.val + p + 1) (M - ij.2.val) z)

theorem analyticAt_positiveTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p : ℕ)
    {z : ℝ} (hz : z < 0) : AnalyticAt ℝ (positiveTail c M p) z := by
  unfold positiveTail
  apply Finset.analyticAt_fun_sum
  intro ij _
  have hi : AnalyticAt ℝ Inv.inv z := analyticAt_id.inv hz.ne
  exact analyticAt_const.mul (((analyticAt_id.pow _).mul hi).mul
    ((analyticAt_halfPhiTail _ _ (inv_nonpos.mpr hz.le)).comp hi))

theorem analyticAt_negativeTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (M p : ℕ)
    {z : ℝ} (hz : z < 0) : AnalyticAt ℝ (negativeTail c M p) z := by
  unfold negativeTail
  apply Finset.analyticAt_fun_sum
  intro ij _
  exact analyticAt_const.mul ((analyticAt_const.mul (analyticAt_id.pow _)).mul
    (analyticAt_halfPhiTail _ _ hz.le))

theorem hasSum_positiveTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M p : ℕ) {z : ℝ} (hz : 1 < |z|) :
    HasSum (fun t : ℕ ↦ differentiatedRational c p ((M : ℝ) + t + 1 / 2) * z⁻¹ ^ (t + 1))
      (positiveTail c M p z) := by
  have hz₀ : z ≠ 0 := by intro h; rw [h, abs_zero] at hz; linarith
  have hzi : |z⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hz
  have he (ij : Fin a × Fin (n + 1)) :
      HasSum (fun t : ℕ ↦ poleWeight c p ij / (((M : ℝ) + t + 1 / 2) + ij.2.val) ^
        (ij.1.val + p + 1) * z⁻¹ ^ (t + 1))
        (poleWeight c p ij * (z ^ (M + ij.2.val) * z⁻¹ *
          halfPhiTail (ij.1.val + p + 1) (M + ij.2.val) z⁻¹)) := by
    let N := M + ij.2.val
    let s := ij.1.val + p + 1
    have he' := (hasSum_halfPhiTail s N hzi).mul_left (poleWeight c p ij * (z ^ N * z⁻¹))
    convert he' using 1
    · funext t
      have href : (t : ℝ) + (N : ℝ) + 1 / 2 = (M : ℝ) + t + 1 / 2 + ij.2.val := by
        simp [N, Nat.cast_add]
        ring
      have hzmul : z ^ N * z⁻¹ * z⁻¹ ^ (t + N) = z⁻¹ ^ (t + 1) := calc
        _ = (z ^ N * (z ^ N)⁻¹) * (z⁻¹ ^ t * z⁻¹) := by
          rw [pow_add _ t N, inv_pow z N]
          ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hz₀), one_mul, pow_succ]
      rw [halfExponent, Nat.cast_add, href]
      change poleWeight c p ij / ((M : ℝ) + t + 1 / 2 + ij.2.val) ^ s * z⁻¹ ^ (t + 1) = _
      rw [← hzmul]
      ring
    · dsimp [N, s]
      ring
  simpa only [differentiatedRational, positiveTail, poleWeight, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun ij _ ↦ he ij)

theorem hasSum_negativeTail {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    {M : ℕ} (hn : n ≤ M) (p : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun t : ℕ ↦ differentiatedRational c p (-((M : ℝ) + t + 1 / 2)) * z ^ (2 * M + t))
      (negativeTail c M p z) := by
  have he (ij : Fin a × Fin (n + 1)) :
      HasSum (fun t : ℕ ↦ poleWeight c p ij / (-((M : ℝ) + t + 1 / 2) + ij.2.val) ^
        (ij.1.val + p + 1) * z ^ (2 * M + t))
        (poleWeight c p ij * ((-1 : ℝ) ^ (ij.1.val + p + 1) * z ^ (M + ij.2.val) *
          halfPhiTail (ij.1.val + p + 1) (M - ij.2.val) z)) := by
    let N := M - ij.2.val
    let s := ij.1.val + p + 1
    have hj : ij.2.val ≤ M := (Nat.le_of_lt_succ ij.2.isLt).trans hn
    have he' := (hasSum_halfPhiTail s N hz).mul_left
      (poleWeight c p ij * ((-1 : ℝ) ^ s * z ^ (M + ij.2.val)))
    convert he' using 1
    · funext t
      have href : (t : ℝ) + N + 1 / 2 = (M : ℝ) + t + 1 / 2 - ij.2.val := by
        dsimp [N]
        rw [Nat.cast_sub hj]
        ring
      have hpow : (M + ij.2.val) + (t + N) = 2 * M + t := by dsimp [N]; omega
      have hsign : (((-1 : ℝ) ^ s)⁻¹) = (-1 : ℝ) ^ s := by
        rw [← inv_pow, inv_neg, inv_one]
      have hneg : -((M : ℝ) + t + 1 / 2) + ij.2.val =
          (-1 : ℝ) * ((M : ℝ) + t + 1 / 2 - ij.2.val) := by ring
      change poleWeight c p ij / (-((M : ℝ) + t + 1 / 2) + ij.2.val) ^ s * z ^ (2 * M + t) = _
      rw [halfExponent, Nat.cast_add, href, hneg, mul_pow, div_eq_mul_inv, mul_inv_rev,
        hsign, ← hpow, pow_add]
      ring
    · ring
  simpa only [differentiatedRational, negativeTail, poleWeight, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun ij _ ↦ he ij)

end EvenBeta
