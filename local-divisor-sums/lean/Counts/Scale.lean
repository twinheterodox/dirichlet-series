module
public import Counts.Exceptional
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real Filter Topology

def width (X : ℕ) := ⌊√(log X)⌋₊
def scale (X : ℕ) := √(√(log X))

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem scale_sq (X : ℕ) : (scale X)^2 = √(log X) := sq_sqrt (sqrt_nonneg _)

theorem scale_fourth {X : ℕ} (hx : 0 < X) : (scale X)^4 = log X := by
  rw [show 4 = 2*2 from rfl, pow_mul, scale_sq,
    sq_sqrt (Real.log_nonneg (by exact_mod_cast hx))]

theorem width_le (X : ℕ) : (width X : ℝ) ≤ (scale X)^2 := by
  rw [scale_sq]; exact Nat.floor_le (sqrt_nonneg _)

theorem width_eventually : ∀ᶠ X in atTop, width X ≤ X ∧ (width X ^ 2)^2 ≤ X := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually ho]
    with X hx h
  have hlog : 0 ≤ log X := Real.log_nonneg (by exact_mod_cast hx)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, one_mul, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (sqrt_nonneg _)] at h
  have hle : ((width X : ℝ)^2)^2 ≤ X := calc
    _ ≤ (log X)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      have hw := width_le X
      rw [scale_sq] at hw
      exact (pow_le_pow_left₀ (by positivity) hw 2).trans_eq (sq_sqrt hlog)
    _ ≤ _ := (pow_le_pow_left₀ hlog h 2).trans_eq (sq_sqrt (by positivity))
  have hh : (width X ^ 2)^2 ≤ X := by exact_mod_cast hle
  exact ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh), hh⟩

theorem weights_scale {X : ℕ} (hx : 3 ≤ X) (ht : 1 ≤ scale X) :
    weight (Icc 1 (width X^2)) ≤ 1 + 4 * log (scale X) ∧
      weight (singles (3*X)) ≤ 10 * scale X := by
  have hx' : 0 < X := by omega
  have he := scale_fourth hx'
  constructor
  · apply (weight_bound _).trans
    rw [Nat.cast_pow]
    have hl : 0 ≤ log (scale X) := log_nonneg ht
    by_cases h : width X = 0
    · simp [h]; linarith
    have hw : (width X:ℝ)^2 ≤ (scale X)^4 := by
      rw [show 4 = 2*2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (width_le X) _
    apply add_le_add_right
    convert Real.log_le_log (by positivity) hw using 1
    rw [Real.log_pow, Nat.cast_ofNat]
  · have h1 := fourth_bound (show 0 < 3*X by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ X by exact_mod_cast hx)
    have h3 : 1 ≤ (scale X)^4 := one_le_pow₀ ht
    have h4 : weight (singles (3*X))^4 ≤ (10 * scale X)^4 := by
      rw [mul_pow]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by linarith) h4

end Counts
