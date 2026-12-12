module

public import GrowingPeriod.Weight

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset Real Filter
open scoped Topology

theorem constant_five : 2 * sqrt (limitGain 5 / 3) = 4 * sqrt (K 5 / 3) := by
  have hr : 0 < limitGain 5 := div_pos kappa_pos (gain_pos _)
  rw [← gain_K,show (5:ℕ).totient = 4 by decide,Nat.cast_ofNat]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  ring

def goal5 (ε : ℝ) := (1-ε) * 4 * sqrt (K 5 / 3)

theorem params {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Primes) (a d : ℝ), Disjoint P (primesOf 5) ∧ 0 < a ∧
      gain P * 3 / 2 < d ∧ d * a ^ 2 < 2 ∧ goal5 ε < a * gain P ∧ two ∈ P := by
  let r := limitGain 5
  let c : ℝ := 3
  have hr : 0 < r := div_pos kappa_pos (gain_pos _)
  have hc : 0 < c := by norm_num [c]
  have ht : goal5 ε < 2 * sqrt (r/c) := by
    have h : 0 < 2 * sqrt (r/c) := by positivity
    unfold goal5
    rw [mul_assoc,← constant_five]
    exact mul_lt_of_lt_one_left h (sub_lt_self _ hε)
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show max 0 (goal5 ε) < 2 * sqrt (r/c) from max_lt (by positivity) ht)
  have hv₀ : 0 < v := (le_max_left _ _).trans_lt hv
  let a := v / r
  have ha : 0 < a := div_pos hv₀ hr
  have har : a * r = v := div_mul_cancel₀ _ hr.ne'
  have ha₁ : goal5 ε < a * r := by rw [har];exact (le_max_right _ _).trans_lt hv
  have ha₂ : a ^ 2 * c * r < 4 := by
    have h := pow_lt_pow_left₀ hv' hv₀.le (show 2 ≠ 0 by decide)
    rw [mul_pow,sq_sqrt (by positivity),← har,mul_pow,← mul_div_assoc] at h
    have h' := (lt_div_iff₀ hc).mp h
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith
  have h₁ := ((gain_tends 5).const_mul a).eventually (lt_mem_nhds ha₁)
  have h₂ := ((gain_tends 5).const_mul (a^2*c)).eventually (gt_mem_nhds ha₂)
  obtain ⟨T,h₁,h₂,hT⟩ := (h₁.and (h₂.and (eventually_ge_atTop ({two} : Primes)))).exists
  let P := T \ primesOf 5
  have hδ : gain P * c / 2 < 2 / a ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    change a ^ 2 * c * gain P < 4 at h₂
    linarith
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hδ
  exact ⟨P,a,d,disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp h).2),ha,hd₁,(lt_div_iff₀ (by positivity)).mp hd₂,h₁,mem_sdiff.mpr ⟨hT (mem_singleton_self _),by rw [mem_primesOf];decide⟩⟩

end GrowingPeriod.Selected
