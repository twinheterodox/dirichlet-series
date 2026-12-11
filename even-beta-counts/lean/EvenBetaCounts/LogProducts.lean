module

public import EvenBetaCounts.ProfileRate
public import Mathlib.Analysis.SpecialFunctions.Log.Sum

@[expose] public section

namespace EvenBetaCounts

open Finset Real

/-- Integral comparison for a translated unit-step log sum. The error is
bounded by the difference of the endpoint logarithms, including when
`t` stays bounded while the number of factors grows. -/
theorem log_grid_bounds {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (m : ℕ) :
    let J := (t + m) * log (t + m) - t * log t - m
    let E := log (t + m) - log t
    J - E ≤ ∑ j ∈ range m, log (t + (j : ℝ) + θ) ∧
      (∑ j ∈ range m, log (t + (j : ℝ) + θ)) ≤ J + E := by
  dsimp only
  have hm : MonotoneOn log (Set.Icc t (t+(m : ℝ))) :=
    strictMonoOn_log.monotoneOn.mono (fun _ h ↦ ht.trans_le h.1)
  have hI := hm.sum_le_integral
  have hJ := hm.integral_le_sum
  rw [integral_log] at hI hJ
  have htel : (∑ j ∈ range m, log (t + ↑(j+1))) - (∑ j ∈ range m, log (t + (j : ℝ))) =
      log (t + m) - log t := by
    rw [← sum_sub_distrib]
    have hh := sum_range_sub (fun j : ℕ ↦ log (t + (j : ℝ))) m
    simpa only [Nat.cast_zero, add_zero] using hh
  have hlo : (∑ j ∈ range m, log (t + (j : ℝ))) ≤ ∑ j ∈ range m, log (t + (j : ℝ) + θ) := by
    apply sum_le_sum
    intro j _
    exact log_le_log (by positivity) (by linarith)
  have hup : (∑ j ∈ range m, log (t + (j : ℝ) + θ)) ≤ ∑ j ∈ range m, log (t + ↑(j+1)) := by
    apply sum_le_sum
    intro j _
    apply log_le_log (by positivity)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  constructor <;> linarith only [hI, hJ, htel, hlo, hup]

/-- The pole grid has step four. The lower bound includes the initial pole
factor separately. -/
theorem pole_log_grid_lower {t : ℝ} (ht : 0 < t) (n : ℕ) :
    log t + ((t+4*n)*log (t+4*n)-t*log t-4*n)/4 ≤
      ∑ j ∈ range (n+1), log (t+4*(j : ℝ)) := by
  let a := t/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : MonotoneOn log (Set.Icc a (a+(n : ℝ))) :=
    strictMonoOn_log.monotoneOn.mono (fun _ h ↦ ha.trans_le h.1)
  have h := hm.integral_le_sum
  rw [integral_log] at h
  have he (x : ℝ) (hx : 0 < x) : log (4*x) = log 4 + log x :=
    log_mul (by norm_num) hx.ne'
  have hsum : (∑ j ∈ range (n+1), log (t+4*(j : ℝ))) =
      log t + ((n : ℝ)*log 4 + ∑ j ∈ range n, log (a + ↑(j+1))) := by
    have hc : (∑ _ ∈ range n, log 4) = (n : ℝ)*log 4 := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [add_comm (log t), ← hc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← he _ (by positivity)]
    congr 1
    dsimp [a]
    ring
  rw [hsum]
  have ha₁ : 4*a = t := by dsimp [a]; ring
  have ha₂ : 4*(a+n) = t+4*n := by dsimp [a]; ring
  rw [← ha₂, ← ha₁, he _ ha, he _ (by positivity)]
  linarith only [h]

/-- Bounded scaled positions give only a logarithmic comparison error. -/
theorem log_grid_error_le {A t : ℝ} {B L n : ℕ} (hB : 0 < B) (hn : 0 < n)
    (ht : 1 / (B : ℝ) ≤ t) (hA : t ≤ A * n) :
    log (t + (L*n : ℕ)) - log t ≤ log (B * (A + L)) + log n := by
  have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht' : 0 < t := (one_div_pos.mpr hBr).trans_le ht
  have hAr : 0 < A := by
    by_contra! hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg hh hnr.le
    linarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hsum : 0 < A + (L : ℝ) := by linarith
  have hupper : t + ((L*n : ℕ) : ℝ) ≤ (A + L) * n := by push_cast; nlinarith only [hA]
  have hlower := log_le_log (one_div_pos.mpr hBr) ht
  rw [one_div, log_inv] at hlower
  have hup := log_le_log (by positivity : 0 < t + ((L*n : ℕ) : ℝ)) hupper
  rw [log_mul hsum.ne' hnr.ne'] at hup
  rw [log_mul hBr.ne' hsum.ne']
  linarith only [hup, hlower]

end EvenBetaCounts
