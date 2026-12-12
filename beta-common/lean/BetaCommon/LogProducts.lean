module

public import BetaCommon.Profile
public import Mathlib.Analysis.SpecialFunctions.Log.Sum

@[expose] public section

namespace BetaCommon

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

open Filter
open scoped Topology

theorem log_one_add_nat_div_tendsto :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ)+1) / (n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h' := h.mul ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1)
  simp only [add_zero, zero_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : 0 < (n : ℝ)+1 := by positivity
  change log ((n : ℝ)+1) / ((n : ℝ)+1) * (1 + 1/(n : ℝ)) = _
  field_simp

theorem eventual_poly_lt_geometric {c d a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * a + c * log ((n : ℝ) + 1) + d ≤ (n : ℝ) * b := by
  have h := (log_one_add_nat_div_tendsto.const_mul c).add (tendsto_const_div_atTop_nhds_zero_nat d)
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const (sub_pos.mpr hab), eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have he : c * (log ((n : ℝ)+1) / n) + d / n = (c*log ((n : ℝ)+1)+d)/n := by ring
  rw [he] at hn
  have := (div_lt_iff₀ hn').mp hn
  linarith only [this]

end BetaCommon
