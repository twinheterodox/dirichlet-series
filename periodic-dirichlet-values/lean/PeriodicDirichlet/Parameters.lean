module

public import PeriodicDirichlet.Constants
public import AsymptoticBeta.Optimize

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology

def target (D : ℕ) (u : Bool) (ε : ℝ) :=
  2 * sqrt (limitGain D / costFactor D u) - ε

theorem choose_parameters (D : ℕ) {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Primes) (a d : ℝ), Disjoint P (primesOf D) ∧ 0 < a ∧
      gain P * C / 2 < d ∧ d * a ^ 2 < 2 ∧ (2 * sqrt (limitGain D / C) - ε) < a * gain P := by
  let r := limitGain D
  let c := C
  have hr : 0 < r := div_pos kappa_pos (gain_pos _)
  have hc : 0 < c := hC
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show max 0 ((2 * sqrt (limitGain D / C) - ε)) < 2 * sqrt (r/c) from
      max_lt (by positivity) (sub_lt_self _ hε))
  have hv₀ : 0 < v := (le_max_left _ _).trans_lt hv
  let a := v / r
  have ha : 0 < a := div_pos hv₀ hr
  have har : a * r = v := div_mul_cancel₀ _ hr.ne'
  have ha₁ : (2 * sqrt (limitGain D / C) - ε) < a * r := by rw [har];exact (le_max_right _ _).trans_lt hv
  have ha₂ : a ^ 2 * c * r < 4 := by
    have h := pow_lt_pow_left₀ hv' hv₀.le (show 2 ≠ 0 by decide)
    rw [mul_pow,sq_sqrt (by positivity),← har,mul_pow,← mul_div_assoc] at h
    have h' := (lt_div_iff₀ hc).mp h
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith
  have h₁ := ((gain_tends D).const_mul a).eventually (lt_mem_nhds ha₁)
  have h₂ := ((gain_tends D).const_mul (a^2*c)).eventually (gt_mem_nhds ha₂)
  obtain ⟨T,h₁,h₂⟩ := (h₁.and h₂).exists
  let P := T \ primesOf D
  have hδ : gain P * c / 2 < 2 / a ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    change a ^ 2 * c * gain P < 4 at h₂
    linarith
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hδ
  exact ⟨P,a,d,disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp h).2),ha,hd₁,(lt_div_iff₀ (by positivity)).mp hd₂,h₁⟩

theorem parameters (D : ℕ) [NeZero D] (u : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Primes) (a d : ℝ), Disjoint P (primesOf D) ∧ 0 < a ∧
      gain P * costFactor D u / 2 < d ∧ d * a ^ 2 < 2 ∧ target D u ε < a * gain P :=
  choose_parameters D (costFactor_pos D u) hε

theorem enough_rows_after (D : ℕ) [NeZero D] (u : Bool) (P : Primes) (R : ℝ) {a t : ℝ}
    (h : t < a * gain P) :
    ∀ᶠ x : ℝ in atTop, t * scale x + 2 ≤ ((free D u P (cutoff a x - R)).card:ℝ) := by
  have ht := scale_top.eventually
    (eventually_ge_atTop (((R + spanD D u P) * gain P + spanD D u P + 2) / (a * gain P - t)))
  filter_upwards [ht] with x hx
  have hle := (div_le_iff₀ (sub_pos.mpr h)).mp hx
  refine le_trans ?_ (free_count D u P (cutoff a x - R))
  unfold cutoff
  linarith

theorem enough_rows (D : ℕ) [NeZero D] (u : Bool) (P : Primes) {a t : ℝ}
    (h : t < a * gain P) :
    ∀ᶠ x : ℝ in atTop, t * scale x + 2 ≤ ((free D u P (cutoff a x)).card:ℝ) := by
  simpa using enough_rows_after D u P 0 h

end PeriodicDirichlet
