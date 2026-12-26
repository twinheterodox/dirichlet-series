module
public import MobiusGap.Abel
public import MobiusGap.Lower
@[expose] public section

/-! In a pair satisfying the two estimates, a fixed second row must occur.
It contributes a strictly positive extra term at the pole. -/
noncomputable section
open Filter Real
open scoped Topology
namespace MobiusGap

variable {a n : ℕ} {f g : ℕ → ℂ} {U V α β : ℝ}

theorem wt_lim (ha : 0 < a) :
    Tendsto (fun t : ℝ => wt (1+t) a) (𝓝[>] 0) (𝓝 (wt 1 a)) := by
  have h : Continuous (fun t : ℝ => wt (1+t) a) := by
    unfold wt
    fun_prop (disch := positivity)
  simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem wt_pos (s : ℝ) (ha : 0 < a) : 0 < wt s a := rpow_pos_of_pos (by positivity) _

theorem gain_lim (hn : 1 < n) :
    Tendsto (fun t : ℝ => gain (1+t) n) (𝓝[>] 0) (𝓝 (gain 1 n)) :=
  ((wt_lim (show 0 < n^2 by positivity)).pow 2).div_const _

theorem Pair.witness (h : Pair f g) (ha : First a g)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1)
    (hV : 0 ≤ V) (hg : Bound g β V) : ∃ n : ℕ, 1 < n ∧ f (a*n) ≠ 0 := by
  by_contra! he
  obtain ⟨v,hv,hv'⟩ := hg.major hV hα (by linarith : β+α=1)
  have hc : wt 1 a * (6/π^2) ≤ 0 * (V * Gamma α) := by
    refine le_of_tendsto_of_tendsto ((wt_lim ha.1).mul Z_residue)
      ((shrink_pow hβ).mul hv) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have l := mul_le_mul_of_nonneg_left (h.no_extra ha he (show 1 < 1+t by linarith)) ht'.le
    have r := mul_le_mul_of_nonneg_left (hv' t ht') (rpow_pos_of_pos ht' β).le
    rw [← mul_assoc,← rpow_add ht',add_comm β,hab,rpow_one] at r
    exact le_trans (by linarith only [l] : wt (1+t) a * (t * Z (1+t)) ≤ t * D g (1+t)) r
  rw [zero_mul] at hc
  exact (mul_pos (wt_pos 1 ha.1) (by positivity : 0 < 6/π^2)).not_ge hc

theorem Pair.strict_row (h : Pair f g) (ha : First a g) (hn : 1 < n) (hz : f (a*n) ≠ 0)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hf : Bound f α U) (hg : Bound g β V) :
    wt 1 a ^ 2 * (1 + gain 1 n) * (6/π^2) ≤ (V * Gamma α) * (U * Gamma β) := by
  obtain ⟨v,hv,hv'⟩ := hg.major hV hα (by linarith : β+α=1)
  obtain ⟨u,hu,hu'⟩ := hf.major hU hβ hab
  refine le_of_tendsto_of_tendsto
    ((((wt_lim ha.1).pow 2).mul ((gain_lim hn).const_add 1)).mul Z_residue) (hv.mul hu) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have l := mul_le_mul_of_nonneg_left (h.lower ha hn hz (show 1 < 1+t by linarith)) ht'.le
  have r₁ := mul_nonneg (rpow_pos_of_pos ht' α).le (D_nn g (1+t))
  have r₂ := mul_nonneg (rpow_pos_of_pos ht' β).le (D_nn f (1+t))
  have r := mul_le_mul (hv' t ht') (hu' t ht') r₂ (r₁.trans (hv' t ht'))
  rw [mul_mul_mul_comm,← rpow_add ht',hab,rpow_one] at r
  linarith only [l,r]

end MobiusGap
