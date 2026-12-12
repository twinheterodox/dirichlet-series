module

public import PoweredBeta.Arithmetic
public import PoweredBeta.DerivativeBound
public import BetaIrrational.I3.Size.Main

@[expose] public section
noncomputable section
namespace PoweredBeta
open Polynomial Finset Filter BetaIrr BetaIrr.I3 BetaIrr.I3.Size
open BetaIrr.Size (wt wt_nonneg sum_range_wt_le)
open scoped Topology

theorem base_eq (m t : ℕ) :
    2 ^ H m * (base (m+1) (gridPoint 1 t) : ℝ) = R m t := by
  have ht (P : ℚ[X]) : aeval (t:ℝ) (substOdd P) = ((P.eval (gridPoint 1 t) : ℚ) : ℝ) := by
    have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (t:ℚ) (substOdd P)
    rw [map_natCast] at h
    change aeval (t:ℝ) (substOdd P) = ((eval (t:ℚ) (substOdd P) : ℚ) : ℝ) at h
    rw [h]
    congr 1
    change eval _ (P.comp (C 2 * X + C 1)) = _
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X]
    simp [gridPoint]
  have he := congrArg (aeval (t:ℝ)) (cross m)
  simp only [map_mul, map_pow, map_ofNat, ht] at he
  have hd := aeval_Dpoly_ne_of_nonpole m t (fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) t])
  have hc : ((eval (gridPoint 1 t) (denominator 35 (nOf m)) : ℚ) : ℝ) ≠ 0 := by
    apply Rat.cast_ne_zero.mpr
    apply denominator_eval_ne
    intro i
    simp only [gridPoint, polePoint, Nat.cast_one, div_one]
    linarith [Nat.cast_nonneg (α := ℚ) t, Nat.cast_nonneg (α := ℚ) i.val]
  rw [R_eq_ratfun, base, Rat.cast_mul, Rat.cast_inv, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_eq_div_iff hc hd).mpr he

theorem base_bound (m t : ℕ) (h : 560*(m+1) < t) :
    0 < R m t ∧ R m t * (Mbd m)^2 ≤ Km m * wt t := by
  have ht : 560 * ((m : ℝ) + 1) + 1 ≤ t := by
    exact_mod_cast (show 560*(m+1)+1 ≤ t from h)
  obtain ⟨hpos,hlog⟩ := log_R_le_fact m t ht
  have hM := Mbd_pos m
  have hR : R m t ≤ Real.exp (Cst m + (nOf m : ℝ) * Phi (t / nOf m)) := by
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    unfold Cst; linarith
  refine ⟨hpos,?_⟩
  rw [Real.exp_add] at hR
  calc
    _ ≤ Real.exp (Cst m) * (Real.exp ((nOf m:ℝ) * (Vcert:ℝ)) *
        (2*(Tm m+1)^2 * wt t)) * (Mbd m ^ 2 + Mbd m) := by
      exact mul_le_mul (hR.trans (mul_le_mul_of_nonneg_left (exp_Phi_le m t ht)
        (Real.exp_pos _).le)) (le_add_of_nonneg_right hM.le) (sq_nonneg _)
        (by have := wt_nonneg t; positivity)
    _ = _ := by rw [Km, Real.exp_add]; ring

theorem grid_bound (m t : ℕ) {q : ℕ} (hq : 0 < q) :
    |(gridScale m q : ℝ) * gridTerm (2*q+1) 1 (poles hq (m+1)) t| ≤
      ((4*(q:ℝ))^2 * Km m)^q * wt t := by
  have hM := Mbd_pos m
  have hK := Km_pos m
  have hw := wt_nonneg t
  rcases le_or_gt t (560*(m+1)) with h|h
  · rw [initial_zero (c := poles hq (m+1)) hq (expansion_exists (d := m+1) hq (le_refl 1)).choose_spec h,
      mul_zero, abs_zero]; positivity
  obtain ⟨hr,hb⟩ := base_bound m t h
  have hy : 1120*((m+1:ℕ):ℚ)+2 ≤ gridPoint 1 t := by
    have ht : 560*((m:ℚ)+1)+1 ≤ t := by exact_mod_cast (show 560*(m+1)+1 ≤ t from h)
    simp only [gridPoint, Nat.cast_one, Nat.cast_add, div_one]; linarith
  have hv := Rat.cast_le (K := ℝ) |>.mpr (major_value hq hy)
  push_cast at hv
  have hu : wt t ≤ 1 := by
    unfold wt; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hscale : 0 < (gridScale m q : ℝ) := Rat.cast_pos.mpr (by unfold gridScale; positivity)
  rw [abs_mul, abs_of_pos hscale, gridTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply (mul_le_mul_of_nonneg_left hv hscale.le).trans
  calc
    _ = ((2:ℝ) ^ H m * (base (m+1) (gridPoint 1 t):ℝ) *
        (2*q*(25008*((m:ℝ)+1)+42))^2)^q := by
      unfold gridScale; push_cast
      rw [pow_mul _ (H m) q, pow_mul _ 2 q, pow_mul _ 2 q, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ ((4*(q:ℝ))^2 * Km m * wt t)^q := by
      rw [base_eq]
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ R m t * (4*q*Mbd m)^2 := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          apply pow_le_pow_left₀ (by positivity)
          unfold Mbd
          nlinarith [Nat.cast_nonneg (α := ℝ) q]
        _ = (4*(q:ℝ))^2 * (R m t * Mbd m ^ 2) := by ring
        _ ≤ _ := by rw [mul_assoc _ (Km m)]; gcongr
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hw hu (Nat.ne_of_gt hq)) (by positivity)

theorem form_bound (m : ℕ) {q : ℕ} (hq : 0 < q) :
    |(gridScale m q : ℝ) * form hq (m+1)| ≤ ((4*(q:ℝ))^2 * Km m)^q := by
  apply le_of_tendsto (tendsto_const_nhds.mul (form_series hq (m+1))).abs
  refine Eventually.of_forall fun N ↦ ?_
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ grid_bound m i hq).trans ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by have := Km_pos m; positivity) (sum_range_wt_le _)

end PoweredBeta
