module

public import GrowingPeriod.Charge

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {η x : ℝ}

def scaleD (x : ℝ) (D : ℕ) := sqrt (x * log (log x) / log (x*D))

def window (x : ℝ) (D : ℕ) (u : Bool) := scaleD x D / sqrt (factorD D u)

structure Range (η x : ℝ) (D : ℕ) : Prop where
  hx : 1 < x
  hl : 1 < log x
  hd : (D:ℝ) ≤ x^(1-η)

variable (W : Range η x D)

include W in
theorem Range.bounds (hη : 0 < η) : log x ≤ log (x*D) ∧ log (x*D) ≤ 2*log x ∧
    log D ≤ (1-η) * log x ∧ (D:ℝ) ≤ x := by
  have hx := W.hx
  have hd : (1:ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  have h := W.hd.trans (rpow_le_rpow_of_exponent_le hx.le (show 1-η ≤ 1 by linarith))
  rw [rpow_one] at h
  have hl := log_le_log (by positivity : (0:ℝ)<D) W.hd
  rw [log_rpow (by positivity : 0<x)] at hl
  rw [log_mul (by positivity) (by positivity)]
  exact ⟨le_add_of_nonneg_right (log_nonneg hd),by linarith [log_le_log (by positivity) h],hl,h⟩

include W in
theorem Range.pos : 0 < log (x*D) := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  exact log_pos (W.hx.trans_le (le_mul_of_one_le_right (zero_lt_one.trans W.hx).le hd))

include W in
theorem Range.window_pos (u : Bool) : 0 < window x D u := by
  have hx := W.hx
  have hh := log_pos W.hl
  have hp := W.pos
  have hf := factorD_pos D u
  unfold window scaleD
  positivity

include W in
theorem Range.square (u : Bool) :
    (window x D u)^2 * factorD D u * log (x*D) = normalizer x := by
  have hx := W.hx
  have hh := log_pos W.hl
  have hp := W.pos
  have hf := factorD_pos D u
  rw [window,div_pow,scaleD,sq_sqrt (by positivity),sq_sqrt hf.le,div_mul_cancel₀ _ hf.ne',
    div_mul_cancel₀ _ hp.ne',normalizer]

include W in
theorem Range.small_window (hη : 0 < η) (u : Bool) :
    window x D u ^ 2 * factorD D u ≤ cutoff 1 x ^ 2 := by
  have hp := log_pos W.hx
  have hf := factorD_pos D u
  apply le_of_mul_le_mul_right _ hp
  rw [cutoff_sq (zero_lt_one.trans W.hx) hp (log_pos W.hl),one_pow,one_mul,div_mul_cancel₀ _ hp.ne']
  exact (mul_le_mul_of_nonneg_left (W.bounds hη).1 (by positivity)).trans_eq (W.square u)

include W in
theorem Range.window_le (hη : 0 < η) (u : Bool) : window x D u ≤ cutoff 1 x := by
  have hh := W.small_window hη u
  have hp : 0 ≤ cutoff 1 x := by unfold cutoff scale;positivity
  nlinarith [le_mul_of_one_le_right (sq_nonneg (window x D u)) (factor_ge D u)]

theorem ranges (η : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ D : ℕ, (D:ℝ) ≤ x^(1-η) → Range η x D := by
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
    with x hx hl
  exact fun _ hd ↦ ⟨hx,hl,hd⟩

end GrowingPeriod
