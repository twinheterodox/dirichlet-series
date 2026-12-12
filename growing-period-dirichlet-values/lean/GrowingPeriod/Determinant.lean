module

public import GrowingPeriod.Window

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Real Filter
open scoped Topology

theorem negative {b e : ℝ} (hb : 0 < b) (he : e < 1) :
    ∀ᶠ x in atTop, e * normalizer x + 200*x +
      (x-b*cutoff 1 x^2-2*order x)*log (b*cutoff 1 x^2/order x) < 0 := by
  have h := (log_cutoff_over (by norm_num : (0:ℝ)<1)).const_mul (1+e)
  filter_upwards [pos_logs,h.eventually (lt_mem_nhds (show e < (1+e)*(1/2) by linarith)),
    rate_negative (by norm_num : (0:ℝ)<1) hb (show (1+e)*1^2 < 2 by linarith) 200]
    with x hx hm hn
  obtain ⟨hx,hl,hll⟩ := hx
  have hh : e * normalizer x ≤ (1+e)*cutoff 1 x^2*log (cutoff 1 x) := by
    rw [cutoff_sq hx hl hll,one_pow,one_mul,normalizer]
    have hu : e < (1+e)*(log (cutoff 1 x)/log x) := hm
    rw [← mul_div_assoc,lt_div_iff₀ hl] at hu
    field_simp
    linarith [mul_le_mul_of_nonneg_left hu.le (show 0 ≤ x*log (log x) by positivity)]
  unfold rate at hn
  linarith

theorem row_budget {c e : ℝ} (hc : 0 < c) (he : e < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : ℕ) [NeZero D] (Q U : Finset ℕ) (f : ZMod D → ℚ)
      (δ : ℕ), Family Q U f → δ ≤ 1 → ¬Matches f δ →
      (∑ q ∈ U, (q.totient:ℝ)) ≤ c * cutoff 1 s^2 →
      log (normalizingFactor U) ≤ e * normalizer s → Q.card ≤ count f δ s + 2 := by
  let b := 64*(1+c)
  have hb : 0 < b := by unfold b;positivity
  have ha : (0:ℝ)<1 := one_pos
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (scale_separation ha hb),
    ht.eventually (negative hb he),ht.eventually ((cutoff_top ha).eventually
      (eventually_ge_atTop 1))] with s hs hx hn hl
  intro D _ Q U f δ hF hd h hm hr
  have hm' : 64 * (1+∑ q ∈ U, (q.totient:ℝ)) ≤ b * cutoff 1 s^2 := by
    unfold b;nlinarith [one_le_pow₀ hl (n := 2)]
  exact even_extension hF hd h hs hm' hx.1 hx.2
    (lt_of_le_of_lt (add_le_add_left (add_le_add_left hr _) _) hn)

end GrowingPeriod
