module

public import EvenBeta.LaplacePhi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Reflection across the reciprocal argument combines the two tails.
This gives the real analytic differential system near `-1` and selects
the even beta values there. -/

namespace EvenBeta

/-- The reflected function of order `j` used in the linear forms. -/
noncomputable def reflectedPhi (j : ℕ) (z : ℝ) : ℝ :=
  z⁻¹ * halfPhi j z⁻¹ - (-1 : ℝ) ^ j * halfPhi j z

theorem analyticAt_reflectedPhi (j : ℕ) {z : ℝ} (hz : z < 0) :
    AnalyticAt ℝ (reflectedPhi j) z := by
  have hi : AnalyticAt ℝ (fun x : ℝ ↦ x⁻¹) z := analyticAt_id.inv hz.ne
  have hp := (analyticAt_halfPhi j (inv_nonpos.mpr hz.le)).comp hi
  exact (hi.mul hp).sub (analyticAt_const.mul (analyticAt_halfPhi j hz.le))

private theorem hasDerivAt_halfPhi_succ (j : ℕ) {z : ℝ} (hz : z < 0) :
    HasDerivAt (halfPhi (j + 1)) ((halfPhi j z - halfPhi (j + 1) z / 2) / z) z := by
  have h := (analyticAt_halfPhi (j + 1) hz.le).differentiableAt.hasDerivAt
  have h' := halfPhi_ode j hz
  change z * deriv (halfPhi (j + 1)) z + halfPhi (j + 1) z / 2 = halfPhi j z at h'
  have he : deriv (halfPhi (j + 1)) z = (halfPhi j z - halfPhi (j + 1) z / 2) / z :=
    (eq_div_iff hz.ne).2 (by linarith only [h'])
  rwa [← he]

theorem mul_deriv_reflectedPhi_succ (j : ℕ) {z : ℝ} (hz : z < 0) :
    z * deriv (reflectedPhi (j + 1)) z =
      -reflectedPhi j z - reflectedPhi (j + 1) z / 2 := by
  have hi := hasDerivAt_inv hz.ne
  have hφ := hasDerivAt_halfPhi_succ j hz
  have hφi := (hasDerivAt_halfPhi_succ j (inv_lt_zero.mpr hz)).comp z hi
  have hd := (hi.mul hφi).sub (hφ.const_mul ((-1 : ℝ) ^ (j + 1)))
  change HasDerivAt (reflectedPhi (j + 1)) _ z at hd
  rw [hd.deriv]
  unfold reflectedPhi
  simp only [Function.comp_apply]
  rw [pow_succ]
  field_simp [hz.ne]
  ring

theorem reflectedPhi_zero {z : ℝ} (hz : z < 0) :
    reflectedPhi 0 z = -(2 : ℝ) / (1 - z) := by
  unfold reflectedPhi halfPhi
  have h₁ : 1 - z ≠ 0 := by linarith
  have he : 1 - z⁻¹ = (z - 1) / z := by field_simp [hz.ne]
  rw [he]
  field_simp [hz.ne, h₁, show z - 1 ≠ 0 by linarith]
  ring

theorem mul_deriv_reflectedPhi_one {z : ℝ} (hz : z < 0) :
    z * deriv (reflectedPhi 1) z = 2 / (1 - z) - reflectedPhi 1 z / 2 := by
  simpa only [Nat.zero_add, reflectedPhi_zero hz, neg_div, neg_neg] using
    mul_deriv_reflectedPhi_succ 0 hz

theorem reflectedPhi_neg_one_eq_reflectedAtNegOne {j : ℕ} (hj : 2 ≤ j) :
    reflectedPhi j (-1) = reflectedAtNegOne j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk : 0 < k := by omega
  rw [reflectedPhi, inv_neg, inv_one, halfPhi, phi_neg_one_eq_beta hk,
    reflectedAtNegOne, phiAtNegOne_eq]

theorem reflectedPhi_one_neg_one : reflectedPhi 1 (-1) = 0 := by
  simp [reflectedPhi]

end EvenBeta
