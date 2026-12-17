module

public import BetaRecovery.Atoms

@[expose] public section
noncomputable section
namespace BetaRecovery

open Filter Topology Finset

def sample (i a M : ℕ) := ∑ m ∈ range M, (-1:ℝ)^m * pole i a m

theorem step (i a M : ℕ) :
    sample i a M + sample i (a+1) M =
    pole i a 0 - (-1:ℝ)^M * pole i a M := by
  have shift (m : ℕ) : pole i (a+1) m = pole i a (m+1 : ℕ) := by
    simp only [pole, Nat.cast_add, Nat.cast_one]
    rw [show (m:ℝ) + (a + 1 + 1/2 : ℝ) = m + 1 + (a + 1/2 : ℝ) by ring]
  unfold sample
  simp_rw [shift]
  rw [← sum_add_distrib]
  simpa only [Nat.cast_zero, mul_add] using alternating_telescoping (fun j => pole i a j) M

theorem tail_zero (i a : ℕ) :
    Tendsto (fun M : ℕ => (-1:ℝ)^M * pole i a M) atTop (𝓝 0) := by
  have ha : Tendsto (fun M : ℕ => (M:ℝ) + (a + 1/2 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun M : ℕ => pole i a M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero i)).comp ha)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_mul] using hp.norm

theorem shift_limit (i a : ℕ) : ∃ r : ℚ,
    Tendsto (fun M => sample i a M - (-1:ℝ)^a * sample i 0 M) atTop (𝓝 (r:ℝ)) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨i.factorial / ((a:ℚ) + 1/2)^(i+1) - r, ?_⟩
    have u := ((tendsto_const_nhds (x := pole i a 0)).sub (tail_zero i a)).sub hr
    have eq (M : ℕ) : sample i (a+1) M - (-1:ℝ)^(a+1) * sample i 0 M =
        (pole i a 0 - (-1:ℝ)^M * pole i a M) - (sample i a M - (-1:ℝ)^a * sample i 0 M) := by
      rw [← step, pow_succ]
      ring
    simp_rw [eq]
    simpa [pole] using u

theorem base_limit (j : ℕ) : Tendsto (sample (2*j+1) 0) atTop (𝓝 (V j)) := by
  have hs : Summable (fun m : ℕ => (-1:ℝ)^m / (2*m+1:ℝ)^(2*j+2)) := by
    apply Summable.of_norm
    have inj : Function.Injective (fun m : ℕ => 2*m+1) := by
      intro a b h; dsimp at h; omega
    simpa [Function.comp_def, norm_div, Real.norm_eq_abs, show ∀ n : ℕ, |2*(n:ℝ)+1| = 2*n+1 from fun n => abs_of_pos (by positivity)]
      using (Real.summable_one_div_nat_pow.mpr (show 1 < 2*j+2 by omega)).comp_injective inj
  have e (M : ℕ) : sample (2*j+1) 0 M =
      (scale j : ℝ) * ∑ m ∈ range M, (-1:ℝ)^m / (2*m+1:ℝ)^(2*j+2) := by
    unfold sample
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have u : (2:ℝ)*m+1 = ((m:ℝ) + (0 + 1/2))*2 := by ring
    simp only [scale, pole, Nat.cast_zero, u, mul_pow, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast]
    field_simp
  rw [show sample (2*j+1) 0 = _ from funext e]
  exact hs.hasSum.tendsto_sum_nat.const_mul _

end BetaRecovery
