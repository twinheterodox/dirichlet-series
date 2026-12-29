module
public import Counts.Nested
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology Real
namespace Pool

def usable (p n : ℕ) := p ∣ n ∧ ¬p^2 ∣ n
def absent (g : Finset ℕ) (n : ℕ) := ¬∃ p ∈ g, usable p n

private theorem miss_bound {g : Finset ℕ} (hg : primeSet g) {X : ℕ} (hx : 0 < X) :
    freq X (absent g) ≤ exp (-loadSum g) + span g/X + ∑ p ∈ g, (1:ℝ)/(p:ℝ)^2 := by
  rw [freq_mean]
  have hprob : ∀ m, (if absent g (m+1) then (1:ℝ) else 0) ≤
      miss g m + ∑ p ∈ g, test (p^2) m := by
    intro m
    have h0 : ∀ p ∈ g, 0 ≤ test (p^2) m := fun _ _ ↦ by unfold test; split <;> simp
    split
    next h =>
      unfold miss
      split
      next he =>
        obtain ⟨p,hp,hd⟩ := he
        have hs : p^2 ∣ m+1 := Classical.byContradiction fun hs ↦ h ⟨p,hp,hd,hs⟩
        rw [zero_add]
        apply le_trans _ (single_le_sum h0 hp)
        simp [test, hs]
      next => exact le_add_of_nonneg_right (sum_nonneg h0)
    next => exact add_nonneg (bounds _ _).1 (sum_nonneg h0)
  apply (mean_mono (X := X) (fun m _ ↦ hprob m)).trans
  rw [mean_add, mean_sum g X (fun p m ↦ test (p^2) m)]
  exact add_le_add (incomplete hg hx) (sum_le_sum fun p hp ↦
    by simpa using test_le (pow_pos (hg _ hp).pos 2) X)

private theorem square_tail {g : Finset ℕ} {Y : ℕ} (hy : 0 < Y) (ha : Above Y g) :
    ∑ p ∈ g, (1:ℝ)/(p:ℝ)^2 ≤ loadSum g / Y := by
  rw [loadSum, sum_div]
  refine sum_le_sum fun p hp ↦ ?_
  have he := ha p hp
  have hp' := hy.trans he
  rw [div_div, pow_two]
  gcongr

theorem group {δ : ℝ} (hδ : 0 < δ) (b : ℕ) :
    ∃ g, primeSet g ∧ Above b g ∧ Rare δ (absent g) := by
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop 0).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity)))).exists
  obtain ⟨Y,hY⟩ := exists_nat_gt ((r+1)/(δ/3))
  have hy : 0 < Y := by exact_mod_cast (lt_trans (by positivity) hY : (0:ℝ) < Y)
  obtain ⟨g,hg,ha,hm,hu⟩ := fresh hr (max b Y)
  have hs := (square_tail (g := g) hy (fun p hp ↦ lt_of_le_of_lt (le_max_right _ _) (ha p hp))).trans
    (div_le_div_of_nonneg_right hu (by positivity))
  have hlt : (r+1)/Y < δ/3 := (div_lt_iff₀' (by positivity)).mpr
    ((div_lt_iff₀ (by positivity : (0:ℝ) < δ/3)).mp hY)
  have hlim : Tendsto (fun X : ℕ ↦ (span g : ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨g,hg,fun p hp ↦ lt_of_le_of_lt (le_max_left _ _) (ha p hp),rare_of_freq ?_⟩
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < δ/3 by positivity))] with X hx hX
  apply (miss_bound hg hx).trans
  have hh := (exp_le_exp.mpr (neg_le_neg hm)).trans_lt hr'
  change (span g:ℝ)/X < δ/3 at hX
  linarith

end Pool
end Counts
