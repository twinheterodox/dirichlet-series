module
public import MobiusGap.Control
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {α β b lo : ℝ} {P : Classifier} {N Y : ℕ}

theorem plus_step {k : ℕ} (hy : 0 < Y) (hk : Y ≤ k) :
    plus (k+1) ≤ (1+r Y) * plus k := by
  unfold plus
  rw [Nat.primesBelow_succ]
  split
  · rw [prod_insert (by simp [Nat.mem_primesBelow])]
    apply mul_le_mul_of_nonneg_right _ (plus_pos k).le
    apply add_le_add le_rfl
    simpa only [one_div,r] using one_div_le_one_div_of_le (by exact_mod_cast hy : 0 < (Y:ℝ))
      (by exact_mod_cast hk : (Y:ℝ) ≤ k)
  · have h : 0 ≤ r Y := inv_nonneg.mpr (by positivity)
    exact le_mul_of_one_le_left (plus_pos k).le (le_add_of_nonneg_right h)

theorem cross (f : ℕ → ℝ) (hy : Y ≤ N) (h₀ : f Y ≤ lo)
    (h₁ : ∀ k, Y ≤ k → f (k+1) ≤ (1+r Y) * f k) (hn : lo < f N) :
    ∃ k, Y ≤ k ∧ k ≤ N ∧ lo < f k ∧ f k ≤ (1+r Y) * lo := by
  induction N, hy using Nat.le_induction with
  | base => exact False.elim (hn.not_ge h₀)
  | succ k hk ih =>
    rcases le_or_gt (f k) lo with hl|hl
    · have h : 0 ≤ r Y := inv_nonneg.mpr (by positivity)
      exact ⟨k+1,by omega,le_rfl,hn,(h₁ k hk).trans (mul_le_mul_of_nonneg_left hl (by positivity))⟩
    obtain ⟨j,hj,hk',h'⟩ := ih hl
    exact ⟨j,hj,by omega,h'⟩

theorem tune (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1)
    (hb : 0 < b) (h : Tendsto (eulerMean α (input P)) atTop (𝓝 b))
    (hp : balanced P α) (hy : 0 < Y) (hl : 0 < lo) :
    ∃ (Q : Classifier) (c : ℝ), balanced Q α ∧ (∀ p, p < Y → Q p = true) ∧
      Tendsto (eulerMean α (input Q)) atTop (𝓝 c) ∧ lo < c ∧ c ≤ (1+r Y) * lo := by
  let t (N : ℕ) := b / eulerMean α (input P) N
  have ht : Tendsto t atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := b)).div h hb.ne'
    rw [div_self hb.ne'] at ht
    exact ht
  have h₀ := ((normalize_lim hα).mul_const (plus Y)).mul ht
  rw [zero_mul,zero_mul] at h₀
  obtain ⟨N,hN,h₁,h₂,h₃⟩ := ((eventually_ge_atTop Y).and ((h₀.eventually
    (gt_mem_nhds hl)).and ((ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
      ((maximal_lim hβ hab).eventually (eventually_gt_atTop (2*lo)))))).exists
  let f (k : ℕ) := normalize α N * plus k * t N
  have hn : lo < f N := by
    change 1 / (2:ℝ) < t N at h₂
    change 2 * lo < normalize α N * plus N at h₃
    have hn := mul_lt_mul_of_pos_right h₃ (show 0 < t N by linarith)
    unfold f
    nlinarith
  have step (k : ℕ) (hk : Y ≤ k) : f (k+1) ≤ (1+r Y) * f k := by
    have ht' : 0 < t N := div_pos hb (mean_pos _ _ _)
    unfold f
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (plus_step hy hk) (normalize_pos _ _).le) ht'.le) ?_
    exact le_of_eq (by ring)
  obtain ⟨k,hk,hk',hc⟩ := cross f hN (le_of_lt h₁) step hn
  refine ⟨adjust P N k,f k,adjust_balanced hp _ _,?_,adjust_lim h hk',hc⟩
  intro p h'
  simp [adjust,h'.trans_le hN,h'.trans_le hk]

end MobiusGap
