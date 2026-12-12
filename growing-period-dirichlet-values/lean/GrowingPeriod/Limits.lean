module

public import GrowingPeriod.Window

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {η x : ℝ}

theorem window_top (hη : 0 < η) (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℕ) [NeZero D], Range η x D →
      ∀ u, M < window x D u := by
  let t := max 1 M
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left ..)
  have hL := log_over_self.comp tendsto_log_atTop
  have hC : Tendsto (fun x : ℝ ↦ (2*log t + log 2)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hu := hC.add hL
  rw [add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hη),ll_top.eventually (eventually_ge_atTop 1)]
    with x he hl
  intro D _ w u
  have hx := w.hx
  have hx' := log_pos hx
  have hf := factorD_pos D u
  have hv := w.window_pos u
  have hw := w.pos
  have hn := congrArg log (w.square u)
  rw [normalizer,log_mul (by positivity) hw.ne',log_mul (by positivity) hf.ne',
    log_pow,log_mul (x := x) (y := log (log x)) (by positivity) (by positivity)] at hn
  push_cast at hn
  obtain ⟨_,h₁,h₂,_⟩ := w.bounds hη
  have hh := log_le_log hw h₁
  rw [log_mul (by norm_num) hx'.ne'] at hh
  have hm : (2*log t+log 2)/log x + log (log x)/log x < η := he
  rw [← add_div,div_lt_iff₀ hx'] at hm
  have hb := (log_le_log hf (factor_le D u)).trans h₂
  apply lt_of_le_of_lt (le_max_right 1 M)
  exact (log_lt_log_iff ht hv).mp (by linarith [log_nonneg hl])

theorem window_height (hη : 0 < η) (a : ℝ) (ha : 0 < a)
    {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℕ) [NeZero D], Range η x D → ∀ u,
      (1+δ)*log (D*(a*window x D u)) + C ≤
      ((1+δ)*(1+2*δ)/2 + δ)*log (x*D) := by
  obtain ⟨c,hc,h⟩ := factor_log hδ
  have ht : Tendsto (fun x : ℝ ↦ ((1+δ)*(2*log a+c)+2*C)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ),
    (cutoff_sq_over 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x he hs
  intro D _ w u
  have hx := w.hx
  have hx' := log_pos hx
  have hf := factorD_pos D u
  have hv := w.window_pos u
  have hw := w.pos
  have hD : (1:ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  have hh := log_le_log (by positivity : 0 < window x D u ^ 2 * factorD D u)
    ((w.small_window hη u).trans (show cutoff 1 x ^ 2 ≤ x by
      simpa using ((div_lt_iff₀ (show 0<x by linarith)).mp hs).le))
  rw [log_mul (by positivity) hf.ne',log_pow] at hh
  push_cast at hh
  have hm := (div_lt_iff₀ hx').mp he
  have hd := log_le_log (by positivity) (w.bounds hη).2.2.2
  rw [log_mul (by positivity : (D:ℝ) ≠ 0) (by positivity),log_mul ha.ne' hv.ne',
    log_mul (by positivity : x ≠ 0) (by positivity)]
  have h₁ := h D u
  have h₂ : 2*(log D+(log a+log (window x D u))) ≤
      (1+2*δ)*(log x+log D) + (2*log a+c) := by
    linarith [mul_nonneg hδ.le hx'.le,mul_nonneg hδ.le (log_nonneg hD)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by positivity),
    mul_nonneg hδ.le (log_nonneg hD),mul_nonneg hδ.le hx'.le]

end GrowingPeriod
