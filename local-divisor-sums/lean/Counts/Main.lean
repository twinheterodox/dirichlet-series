module
public import Counts.Limits
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

theorem individual {n : ℕ} (hn : 0 < n) :
    ∃ A : Set ℕ, 0 ∉ A ∧ fits (table correction) A 2 n := by
  have h : ∀ j ≤ 0, largeRows (n+j) 0 := by
    intro j _ J hj
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact row_pos (by omega) (mem_queries.mp hj).1
  obtain ⟨A,ha,hf⟩ := window admissible hn h
  exact ⟨A,ha,hf 0 le_rfl⟩

theorem nonglobal : ¬∃ A : Set ℕ, ∀ n : ℕ, 0 < n → count A n = table correction n := by
  rintro ⟨A,ha⟩
  obtain ⟨X,hx,he,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (before.2.2.and (margin_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have full : chance X (fits (table correction) A 2) = 1 := by
    have heq : (Ioc X (2*X)).filter (fits (table correction) A 2) = Ioc X (2*X) := by
      apply filter_true_of_mem
      intro n hn
      have hp := hx.trans (mem_Ioc.mp hn).1
      exact fits_of_queries hp fun _ h ↦ ha _ (row_pos hp (mem_queries.mp h).1)
    rw [chance, heq, Nat.card_Ioc, show 2*X-X=X by omega, div_self (by positivity)]
  have h := he.2 A
  rw [full, zero_add] at h
  exact hm.not_ge h

/-- The simultaneous existence assertion in the abstract, with real sampling scales.
Even for a fixed positive n all the rows for that n alone can be met together. -/
theorem matching_divisor_counts :
    ∃ (F : ℕ → ℕ) (A : Set ℕ), 0 ∉ A ∧
      (¬∃ B : Set ℕ, ∀ n : ℕ, 0 < n → count B n = F n) ∧
      (∀ n : ℕ, 0 < n → ∃ B : Set ℕ, 0 ∉ B ∧ fits F B 2 n) ∧
      Tendsto (fun X ↦ probability X (fits F A 0)) atTop (𝓝 1) ∧
      Tendsto (fun X ↦ probability X (fits F A 1)) atTop (𝓝 (Real.exp (-1))) ∧
      Tendsto (fun X ↦ probability X (fits F A 2)) atTop (𝓝 0) ∧
      Tendsto (optimum F 0) atTop (𝓝 1) ∧
      Tendsto (optimum F 1) atTop (𝓝 (Real.exp (-1))) ∧
      Tendsto (optimum F 2) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ probability X (sampled F X)) atTop (𝓝 1) := by
  obtain ⟨h0,h1,h2⟩ := before
  exact ⟨table correction, ordinary, ordinary_pos, nonglobal, fun _ ↦ individual,
    (limits h0).1, (limits h1).1, (limits h2).1,
    (limits h0).2, (limits h1).2, (limits h2).2, sampled_limit⟩

end Counts
