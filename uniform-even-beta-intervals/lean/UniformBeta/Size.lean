module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import UniformBeta.Criterion
public import UniformBeta.Zeros
public import FifteenBeta.Size

@[expose] public section
noncomputable section
namespace UniformBeta
open BetaCommon Polynomial Finset Filter BetaIrr BetaIrr.Fifteen BetaIrr.Fifteen.Size
open BetaIrr.Size (wt wt_nonneg sum_range_wt_le)
open scoped Topology
open PoweredBeta (valueAt polePoint Pole major_den denominator valueAt_eq_coeff gridPoint gridTerm)
open FifteenBeta (poles base H major_num expansion_exists base_bound base_eq)

/-- Coordinate conversion including the extra derivatives. -/
def gridScale (m q r : ℕ) : ℚ := 2^(H m*q) * 2^(2*r)

theorem major_value (r : ℕ) {q d : ℕ} (hq : 0 < q) {y : ℚ} (hy : 144*(d:ℚ)+2 ≤ y) :
    |valueAt (2*r+1) (poles hq d) y| ≤ base d y ^ q * (q * (4626*(d:ℚ)+38))^(2*r) := by
  have hy' : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have hp (i : Pole (96*d)) : y ≠ polePoint i := by
    unfold polePoint; linarith [Nat.cast_nonneg (α := ℚ) i.val]
  have h := ((major_num d hy).mul (major_den 31 (96*d) hy')).pow q
  have he : denominator (31*q) (96*d) = denominator 31 (96*d)^q := by
    simp only [denominator, poleFactor, ← prod_pow, pow_mul]
  rw [valueAt_eq_coeff (c := poles hq d) (show Odd (2*r+1) from ⟨r,rfl⟩)
    (expansion_exists (d := d) hq (le_refl 1)).choose_spec hp,
    Nat.add_sub_cancel, he, map_pow, map_pow, ← PowerSeries.inv_pow, ← mul_pow]
  apply (h.mono le_rfl (T := q * (4626*(d:ℚ)+38)) ?_).bound
  push_cast; exact le_of_eq (by ring)

theorem grid_bound (m t : ℕ) {q : ℕ} (hq : 0 < q) {r : ℕ} (hr : 2*r < 3*q) :
    |(gridScale m q r : ℝ) * gridTerm (2*r+1) 1 (poles hq (m+1)) t| ≤
      (4*(q:ℝ)*Mbd m)^(2*r) * Km m ^ q * wt t := by
  have hM := Mbd_pos m
  have hK := Km_pos m
  have hw := wt_nonneg t
  rcases le_or_gt t (72*(m+1)) with h|h
  · rw [initial_zero (c := poles hq (m+1)) hr (expansion_exists (d := m+1) hq (le_refl 1)).choose_spec h,
      mul_zero, abs_zero]; positivity
  obtain ⟨hr,hb⟩ := base_bound m t h
  have hy : 144*((m+1:ℕ):ℚ)+2 ≤ gridPoint 1 t := by
    have ht : 72*((m:ℚ)+1)+1 ≤ t := by exact_mod_cast (show 72*(m+1)+1 ≤ t from h)
    simp only [gridPoint, Nat.cast_one, Nat.cast_add, div_one]; linarith
  have hv := Rat.cast_le (K := ℝ) |>.mpr (major_value r hq hy)
  push_cast at hv
  have hu : wt t ≤ 1 := by
    unfold wt; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hscale : 0 < (gridScale m q r : ℝ) := Rat.cast_pos.mpr (by unfold gridScale; positivity)
  rw [abs_mul, abs_of_pos hscale, gridTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply (mul_le_mul_of_nonneg_left hv hscale.le).trans
  have hM1 : 1 ≤ Mbd m := by unfold Mbd; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR : R m t ≤ Km m * wt t := by
    apply le_trans _ hb
    exact le_mul_of_one_le_right hr.le (one_le_pow₀ hM1)
  calc
    _ = (2*q*(4626*((m:ℝ)+1)+38))^(2*r) *
        ((2:ℝ) ^ H m * (base (m+1) (gridPoint 1 t):ℝ))^q := by
      unfold gridScale
      push_cast
      rw [pow_mul (2:ℝ) (H m) q]
      simp only [mul_pow]
      ring
    _ ≤ (4*(q:ℝ)*Mbd m)^(2*r) * (Km m * wt t)^q := by
      rw [base_eq]
      gcongr
      · norm_num
      · unfold Mbd; linarith [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ _ := by
      rw [mul_pow (Km m), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hw hu (Nat.ne_of_gt hq)) (by positivity)

theorem form_bound (m : ℕ) {q : ℕ} (hq : 0 < q) {r : ℕ} (hr : 2*r < 3*q) :
    |(gridScale m q r : ℝ) * form r hq (m+1)| ≤ (4*(q:ℝ)*Mbd m)^(2*r) * Km m ^ q := by
  apply le_of_tendsto (tendsto_const_nhds.mul (form_series r hq (m+1))).abs
  refine Eventually.of_forall fun N ↦ ?_
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ grid_bound m i hq hr).trans ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by have := Km_pos m; have := Mbd_pos m; positivity) (sum_range_wt_le _)

end UniformBeta
