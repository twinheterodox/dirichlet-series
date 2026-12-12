module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import FifteenBeta.Size.RBound
public import BetaIrrational.Size.Common

@[expose] public section


namespace BetaIrr.Fifteen.Size

open Real Finset Filter Topology
open BetaIrr.Size (wt wt_nonneg summable_wt tsum_wt_le)

noncomputable def Mbd (m : ℕ) : ℝ := 21642 * ((m : ℝ) + 1)

/-- The constant `C_m = -G log n! + G(log(n+1) + 1) + 34`. -/
noncomputable def Cst (m : ℕ) : ℝ :=
  -(G : ℝ) * Real.log ((nOf m).factorial : ℝ) + (G : ℝ) * (Real.log ((nOf m : ℝ) + 1) + 1) + 34

/-- `T = 3n = 288(m+1)`. -/
noncomputable def Tm (m : ℕ) : ℝ := 288 * ((m : ℝ) + 1)

/-- The prefactor `K_m = (M² + M) e^{C_m + n V} · 2 (T+1)²`. -/
noncomputable def Km (m : ℕ) : ℝ :=
  (Mbd m ^ 2 + Mbd m) * Real.exp (Cst m + (nOf m : ℝ) * (Vcert : ℝ)) * (2 * (Tm m + 1) ^ 2)

lemma Mbd_pos (m : ℕ) : 0 < Mbd m := by unfold Mbd; positivity

lemma Km_pos (m : ℕ) : 0 < Km m := by
  unfold Km
  have := Mbd_pos m
  have : 0 < Tm m := by unfold Tm; positivity
  positivity

/-- `e^{nΦ(t/n)} ≤ e^{nV} · 2(T+1)² w(t)` for `t ≥ rn + 1`. -/
lemma exp_Phi_le (m t : ℕ) (ht : 72 * ((m : ℝ) + 1) + 1 ≤ t) :
    Real.exp ((nOf m : ℝ) * Phi (t / nOf m)) ≤
      Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) * (2 * (Tm m + 1) ^ 2 * wt t) := by
  have hn : (nOf m : ℝ) = 96 * ((m : ℝ) + 1) := nOf_real m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnpos : (0 : ℝ) < nOf m := by rw [hn]; positivity
  have ht0 : (0 : ℝ) < t := by linarith
  have hx : 3 / 4 ≤ (t : ℝ) / nOf m := by rw [le_div_iff₀ hnpos, hn]; linarith
  have hT : Tm m = 3 * (nOf m : ℝ) := by rw [Tm, hn]; ring
  have hTpos : 0 < Tm m := by rw [hT]; positivity
  rcases le_or_gt (t : ℝ) (Tm m) with h | h
  · -- `t ≤ T`: weight factor at least one
    have h1 : Real.exp ((nOf m : ℝ) * Phi (t / nOf m)) ≤ Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Phi_le_V hx) hnpos.le)
    have h2 : 1 ≤ 2 * (Tm m + 1) ^ 2 * wt t := by
      unfold wt
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : 0 < Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) := Real.exp_pos _
    nlinarith
  · -- `t > T`: tail decay
    have hx3 : 3 ≤ (t : ℝ) / nOf m := by rw [le_div_iff₀ hnpos]; linarith
    have hP := Phi_le_tail hx3
    have hq : (t : ℝ) / nOf m / 3 = t / Tm m := by rw [hT]; field_simp
    rw [hq] at hP
    have hlog : 0 ≤ Real.log (t / Tm m) := Real.log_nonneg (by rw [le_div_iff₀ hTpos]; linarith)
    have hn2 : (2 : ℝ) ≤ 4 * nOf m := by rw [hn]; nlinarith
    have hE : (nOf m : ℝ) * Phi (t / nOf m) ≤
        (nOf m : ℝ) * (Vcert : ℝ) - 2 * Real.log (t / Tm m) := by
      have := mul_le_mul_of_nonneg_left hP hnpos.le
      nlinarith
    have h1 := Real.exp_le_exp.mpr hE
    rw [Real.exp_sub] at h1
    have h2 : Real.exp (2 * Real.log (t / Tm m)) = (t / Tm m) ^ 2 := by
      rw [← Real.log_rpow (by positivity), Real.exp_log (by positivity)]
      norm_num
    rw [h2] at h1
    have h3 : 1 / (t / Tm m) ^ 2 ≤ 2 * (Tm m + 1) ^ 2 * wt t := by
      unfold wt
      rw [div_pow, one_div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (Tm m) ^ 2 ≤ (Tm m + 1) ^ 2 := by nlinarith
      have h4 : ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤ 2 * (t : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc Real.exp ((nOf m : ℝ) * Phi (t / nOf m))
        ≤ Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) / (t / Tm m) ^ 2 := h1
      _ = Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) * (1 / (t / Tm m) ^ 2) := by ring
      _ ≤ Real.exp ((nOf m : ℝ) * (Vcert : ℝ)) * (2 * (Tm m + 1) ^ 2 * wt t) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- The constant `A₀` in the error term. -/
noncomputable def A0 : ℝ :=
  (G : ℝ) * (Real.log 97 + 1) + 34 + 2 * Real.log 2 + 2 * Real.log 21642 + 2 * Real.log 289

/-- The error term `εL m = (A₀ + 22 log(m+1)) / (96 (m+1))`. -/
noncomputable def epsL (m : ℕ) : ℝ := (A0 + 22 * Real.log ((m : ℝ) + 1)) / (96 * ((m : ℝ) + 1))

lemma epsL_tendsto : Tendsto epsL atTop (𝓝 0) := by
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (96 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 96 0 1 (by norm_num)
  have h2 : Tendsto (fun x : ℝ => A0 / (96 * x)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := A0)).div_atTop
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 96 by norm_num))
    simpa using this
  have h3 := (h2.add (h1.const_mul 22)).comp hx
  simp only [pow_one, add_zero, mul_zero] at h3
  refine h3.congr (fun m => ?_)
  simp only [Function.comp, epsL]
  ring

lemma log_Km_le (m : ℕ) : Real.log (Km m) ≤
    -(G : ℝ) * Real.log ((nOf m).factorial : ℝ) + (nOf m : ℝ) * ((Vcert : ℝ) + epsL m) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hn : (nOf m : ℝ) = 96 * ((m : ℝ) + 1) := nOf_real m
  have hM := Mbd_pos m
  have hT : 0 < Tm m := by unfold Tm; positivity
  unfold Km
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  -- the three logarithmic error terms
  have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm1
  have e1 : Real.log (Mbd m ^ 2 + Mbd m) ≤
      Real.log 2 + 2 * Real.log 21642 + 2 * Real.log ((m : ℝ) + 1) := by
    have hb : Mbd m ^ 2 + Mbd m ≤ 2 * (21642 ^ 2 * ((m : ℝ) + 1) ^ 2) := by
      unfold Mbd; nlinarith
    calc Real.log (Mbd m ^ 2 + Mbd m) ≤ Real.log (2 * (21642 ^ 2 * ((m : ℝ) + 1) ^ 2)) :=
          Real.log_le_log (by positivity) hb
      _ = _ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]
          push_cast; ring
  have e2 : Real.log (Tm m + 1) ≤ Real.log 289 + Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by unfold Tm; nlinarith)
  have e3 : Real.log ((nOf m : ℝ) + 1) ≤ Real.log 97 + Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by rw [hn]; nlinarith)
  have hG : (G : ℝ) = 221 / 16 := by norm_num [G]
  have hneps : (nOf m : ℝ) * epsL m = A0 + 22 * Real.log ((m : ℝ) + 1) := by
    unfold epsL; rw [hn]; field_simp
  unfold Cst
  have hsplit : (nOf m : ℝ) * ((Vcert : ℝ) + epsL m) =
      (nOf m : ℝ) * (Vcert : ℝ) + (A0 + 22 * Real.log ((m : ℝ) + 1)) := by
    rw [mul_add, hneps]
  rw [hsplit]
  unfold A0
  rw [hG]
  push_cast
  linarith [e1, e2, e3, hlogm]

end BetaIrr.Fifteen.Size
