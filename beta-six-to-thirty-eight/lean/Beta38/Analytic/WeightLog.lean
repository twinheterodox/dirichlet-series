module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/WeightLog.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.WeightStirling

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Real Set MeasureTheory intervalIntegral

def flog (y x : ℝ) : ℝ := Real.log ‖zPt y + (x : ℂ)‖

theorem zPt_add_re (y x : ℝ) : (zPt y + (x : ℂ)).re = 1 + 6 * y + x := by
  simp [zPt, eta]

theorem zPt_add_im (y x : ℝ) : (zPt y + (x : ℂ)).im = y := by
  simp [zPt, eta]

theorem re_le_norm_zPt_add (y x : ℝ) : 1 + 6 * y + x ≤ ‖zPt y + (x : ℂ)‖ := by
  rw [← zPt_add_re]; exact Complex.re_le_norm _

theorem norm_zPt_add_pos {y x : ℝ} (hy : 0 ≤ y) (hx : -1 < x) : 0 < ‖zPt y + (x : ℂ)‖ := by
  have := re_le_norm_zPt_add y x; linarith

theorem sq_norm_zPt_add (y x : ℝ) : ‖zPt y + (x : ℂ)‖ ^ 2 = (1 + 6 * y + x) ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, zPt_add_re, zPt_add_im]; ring

theorem flog_monotoneOn {y : ℝ} (hy : 0 ≤ y) : MonotoneOn (flog y) (Ioi (-1)) := by
  intro x hx x' hx' hxx'
  simp only [mem_Ioi] at hx hx'
  unfold flog
  apply Real.log_le_log (norm_zPt_add_pos hy hx)
  have h1 := sq_norm_zPt_add y x
  have h2 := sq_norm_zPt_add y x'
  have h3 : ‖zPt y + (x : ℂ)‖ ^ 2 ≤ ‖zPt y + (x' : ℂ)‖ ^ 2 := by
    rw [h1, h2]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h3

theorem flog_intervalIntegrable (y a b : ℝ) : IntervalIntegrable (flog y) volume a b := by
  have h : MeromorphicOn (fun x : ℝ => zPt y + (x : ℂ)) (uIcc a b) := by
    apply AnalyticOnNhd.meromorphicOn
    intro x _
    exact analyticAt_const.add (Complex.ofRealCLM.analyticAt x)
  exact h.intervalIntegrable_log_norm

theorem log_one_add_le_flog {y x : ℝ} (hy : 0 ≤ y) (hx : -1 < x) : Real.log (1 + x) ≤ flog y x := by
  unfold flog
  apply Real.log_le_log (by linarith)
  have := re_le_norm_zPt_add y x; linarith

theorem flog_le {y x : ℝ} (hy : 0 ≤ y) (hx : -1 < x) :
    flog y x ≤ Real.log (‖zPt y‖ + |x|) := by
  unfold flog
  apply Real.log_le_log (norm_zPt_add_pos hy hx)
  calc ‖zPt y + (x : ℂ)‖ ≤ ‖zPt y‖ + ‖(x : ℂ)‖ := norm_add_le _ _
    _ = ‖zPt y‖ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]

theorem integral_flog_left_ge {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    ε * Real.log ε - ε ≤ ∫ x in (-1 : ℝ)..(-1 + ε), flog y x := by
  have hint : IntervalIntegrable (fun x : ℝ => Real.log (x + 1)) volume (-1) (-1 + ε) := by
    have := (intervalIntegrable_log' (a := (0 : ℝ)) (b := ε)).comp_add_right 1
    have e : (-1 : ℝ) + ε = ε - 1 := by ring
    rw [e]; simpa using this
  have h1 : ∫ x in (-1 : ℝ)..(-1 + ε), Real.log (x + 1) = ε * Real.log ε - ε := by
    rw [intervalIntegral.integral_comp_add_right (fun x => Real.log x) 1]
    norm_num [integral_log_from_zero]
  rw [← h1]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hint (flog_intervalIntegrable y _ _)
  intro x hx
  rw [add_comm]
  exact log_one_add_le_flog hy hx.1

theorem integral_flog_right_le {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ x in (1 : ℝ)..(1 + δ), flog y x ≤ δ * Real.log (‖zPt y‖ + 2) := by
  have h : ∫ x in (1 : ℝ)..(1 + δ), flog y x ≤ ∫ x in (1 : ℝ)..(1 + δ), Real.log (‖zPt y‖ + 2) := by
    apply intervalIntegral.integral_mono_on (by linarith) (flog_intervalIntegrable y _ _)
      intervalIntegrable_const
    intro x hx
    refine (flog_le hy (by linarith [hx.1])).trans ?_
    apply Real.log_le_log
    · have : 0 ≤ ‖zPt y‖ := norm_nonneg _
      have : 0 < |x| := abs_pos.mpr (by linarith [hx.1])
      linarith
    · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const]; simp

theorem sum_Icc_eq_sum_range (b : ℕ) (h : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-(b : ℤ)) b, h j = ∑ i ∈ Finset.range (2 * b + 1), h ((i : ℤ) - b) := by
  symm
  apply Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - b) (fun j : ℤ => (j + b).toNat)
  · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  · intro i _; simp
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro i _; rfl

theorem sum_flog_num_le {y : ℝ} (hy : 0 ≤ y) (b : ℕ) (M : ℝ) (hbM : (b : ℝ) = M) (hM : 2 ≤ M) :
    ∑ j ∈ Finset.Icc (-(b : ℤ)) b, flog y (((j : ℝ) + 1 / 2) / M) ≤
      M * (∫ x in (-1 : ℝ)..1, flog y x) + Real.log (2 * M) / 2 + 1 / 2 +
        3 / 2 * Real.log (‖zPt y‖ + 2) := by
  have hM0 : 0 < M := by linarith
  set g : ℝ → ℝ := fun u => flog y (u / M) with hg
  set x₀ : ℝ := -(b : ℝ) + 1 / 2 with hx₀
  rw [sum_Icc_eq_sum_range]
  have hterm : ∀ i : ℕ, flog y (((((i : ℤ) - b : ℤ) : ℝ) + 1 / 2) / M) = g (x₀ + i) := by
    intro i; simp only [hg, hx₀]; push_cast; ring_nf
  simp_rw [hterm]
  have hmono : MonotoneOn g (Icc x₀ (x₀ + ((2 * b + 1 : ℕ) : ℝ))) := by
    intro u hu u' hu' huu'
    apply flog_monotoneOn hy
    · simp only [mem_Ioi]; rw [lt_div_iff₀ hM0]; linarith [hu.1]
    · simp only [mem_Ioi]; rw [lt_div_iff₀ hM0]; linarith [hu'.1]
    · exact div_le_div_of_nonneg_right huu' hM0.le
  have h1 := hmono.sum_le_integral
  rw [hg, intervalIntegral.integral_comp_div (fun x => flog y x) hM0.ne', smul_eq_mul] at h1
  refine h1.trans ?_
  -- endpoints
  have ep1 : x₀ / M = -1 + 1 / (2 * M) := by rw [hx₀, hbM]; field_simp
  have ep2 : (x₀ + ((2 * b + 1 : ℕ) : ℝ)) / M = 1 + 3 / (2 * M) := by
    rw [hx₀]; push_cast; rw [hbM]; field_simp; ring
  rw [ep1, ep2]
  set ε := 1 / (2 * M) with hε
  set δ := 3 / (2 * M) with hδ
  have hε0 : 0 < ε := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hsplit : ∫ x in (-1 + ε)..(1 + δ), flog y x =
      (∫ x in (-1 : ℝ)..1, flog y x) + (∫ x in (1 : ℝ)..(1 + δ), flog y x) -
        ∫ x in (-1 : ℝ)..(-1 + ε), flog y x := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (flog_intervalIntegrable y (-1) (-1 + ε))
      (flog_intervalIntegrable y (-1 + ε) (1 + δ))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (flog_intervalIntegrable y (-1) 1)
      (flog_intervalIntegrable y 1 (1 + δ))
    linarith
  rw [hsplit]
  have hL := integral_flog_left_ge hy hε0
  have hR := integral_flog_right_le hy hδ0 hδ1
  have hMε : M * (ε * Real.log ε - ε) = -(Real.log (2 * M) / 2) - 1 / 2 := by
    rw [hε, one_div, Real.log_inv]; field_simp
  have hMδ : M * (δ * Real.log (‖zPt y‖ + 2)) = 3 / 2 * Real.log (‖zPt y‖ + 2) := by
    rw [hδ]; field_simp
  have e1 := mul_le_mul_of_nonneg_left hL hM0.le
  have e2 := mul_le_mul_of_nonneg_left hR hM0.le
  rw [hMε] at e1; rw [hMδ] at e2
  nlinarith

theorem integral_flog_den_le {y : ℝ} (hy : 0 ≤ y) (a : ℕ) (M : ℝ) (hM : 0 < M) (haM : (a : ℝ) < M) :
    M * ∫ x in (-((a : ℝ) / M))..((a : ℝ) / M), flog y x ≤
      ∑ k ∈ Finset.range a, (flog y (-(k : ℝ) / M) + flog y (((k : ℝ) + 1) / M)) := by
  set g : ℝ → ℝ := fun u => flog y (u / M) with hg
  have hmono : MonotoneOn g (Icc (-(a : ℝ)) a) := by
    intro u hu u' hu' huu'
    apply flog_monotoneOn hy
    · simp only [mem_Ioi]; rw [lt_div_iff₀ hM]; linarith [hu.1]
    · simp only [mem_Ioi]; rw [lt_div_iff₀ hM]; linarith [hu'.1]
    · exact div_le_div_of_nonneg_right huu' hM.le
  have hR : ∫ x in (0 : ℝ)..(0 + a), g x ≤ ∑ i ∈ Finset.range a, g (0 + ((i + 1 : ℕ) : ℝ)) :=
    MonotoneOn.integral_le_sum (hmono.mono (by
      intro u hu; simp only [zero_add, mem_Icc] at hu ⊢
      constructor <;> linarith [hu.1, hu.2, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]))
  have hL : ∫ x in (-(a : ℝ))..(-(a : ℝ) + a), g x ≤
      ∑ i ∈ Finset.range a, g (-(a : ℝ) + ((i + 1 : ℕ) : ℝ)) :=
    MonotoneOn.integral_le_sum (hmono.mono (by
      intro u hu; simp only [neg_add_cancel, mem_Icc] at hu ⊢
      constructor <;> linarith [hu.1, hu.2, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]))
  rw [zero_add, hg, intervalIntegral.integral_comp_div (fun x => flog y x) hM.ne', smul_eq_mul,
    zero_div] at hR
  rw [neg_add_cancel, hg, intervalIntegral.integral_comp_div (fun x => flog y x) hM.ne', smul_eq_mul,
    zero_div, neg_div] at hL
  -- reflect the left sum
  have hrefl : ∑ i ∈ Finset.range a, g (-(a : ℝ) + ((i + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range a, flog y (-(k : ℝ) / M) := by
    rw [← Finset.sum_range_reflect (fun k : ℕ => flog y (-(k : ℝ) / M)) a]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have hc : ((a - 1 - i : ℕ) : ℝ) + i + 1 = a := by
      have : a - 1 - i + i + 1 = a := by omega
      exact_mod_cast this
    have harg : -(a : ℝ) + ((i + 1 : ℕ) : ℝ) = -((a - 1 - i : ℕ) : ℝ) := by push_cast; linarith
    show flog y ((-(a : ℝ) + ((i + 1 : ℕ) : ℝ)) / M) = flog y (-((a - 1 - i : ℕ) : ℝ) / M)
    rw [harg]
  have hright : ∑ i ∈ Finset.range a, g (0 + ((i + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range a, flog y (((k : ℝ) + 1) / M) := by
    apply Finset.sum_congr rfl; intro i _; simp [hg]
  rw [hrefl] at hL; rw [hright] at hR
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (flog_intervalIntegrable y (-((a : ℝ) / M)) 0) (flog_intervalIntegrable y 0 ((a : ℝ) / M))
  rw [Finset.sum_add_distrib, ← hadd, mul_add]
  linarith

end Beta38.Analytic.CO
