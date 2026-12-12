module

public import AsymptoticBeta.GridCost
public import AsymptoticBeta.Rate

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real Filter
open scoped Topology

/-- Pick the finite set of odd primes before sending the exponent to infinity. -/
theorem choose_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Finset Nat.Primes) (a d : ℝ), two ∉ P ∧ 0 < a ∧ density P / 2 < d ∧
      d * a ^ 2 < 2 ∧ 2 * sqrt (kappa / 3) - ε < a * density P := by
  let r := kappa / 3
  let u := 2 * sqrt r - ε
  have hr : 0 < r := div_pos kappa_pos (by norm_num)
  have hr' : 0 < 2 * sqrt r := by positivity
  obtain ⟨v, hv, hv'⟩ := exists_between
    (show max 0 u < 2 * sqrt r from max_lt hr' (sub_lt_self _ hε))
  have hv₀ : 0 < v := (le_max_left _ _).trans_lt hv
  let a := v / r
  have ha : 0 < a := div_pos hv₀ hr
  have har : a * r = v := div_mul_cancel₀ _ hr.ne'
  have ha₁ : u < a * r := by rw [har]; exact (le_max_right _ _).trans_lt hv
  have ha₂ : a ^ 2 * r < 4 := by
    have h := pow_lt_pow_left₀ hv' hv₀.le (show 2 ≠ 0 by decide)
    rw [mul_pow, sq_sqrt hr.le, ← har, mul_pow] at h
    apply lt_of_mul_lt_mul_right _ hr.le
    nlinarith
  have h₁ := (density_tends.const_mul a).eventually (lt_mem_nhds ha₁)
  have h₂ := (density_tends.const_mul (a^2)).eventually (gt_mem_nhds ha₂)
  obtain ⟨T,h₁,h₂⟩ := (h₁.and h₂).exists
  let P := T.erase two
  have hδ : density P / 2 < 2 / a ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    change a ^ 2 * density P < 4 at h₂
    linarith
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hδ
  exact ⟨P,a,d,notMem_erase _ _,ha,hd₁,(lt_div_iff₀ (by positivity)).mp hd₂,h₁⟩

theorem scale_top : Tendsto scale atTop atTop := by
  simpa only [show cutoff 1 = scale by funext x; simp [cutoff]] using
    (cutoff_top (a := 1) one_pos)

theorem large_grids (P : Finset Nat.Primes) {a t : ℝ} (h : t < a * density P) :
    ∀ᶠ x : ℝ in atTop, t * scale x ≤ ((grids P (cutoff a x)).card : ℝ) := by
  have ht := scale_top.eventually
    (eventually_ge_atTop ((period P : ℝ) / (a * density P - t)))
  filter_upwards [ht] with x hx
  have hle := (div_le_iff₀ (sub_pos.mpr h)).mp hx
  refine le_trans ?_ (grids_card_lower P (cutoff a x))
  unfold cutoff
  linarith

end AsymptoticBeta
