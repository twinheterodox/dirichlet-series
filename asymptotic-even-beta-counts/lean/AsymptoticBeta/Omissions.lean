module

public import AsymptoticBeta.Finish

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Classical

/-- The estimate survives removal of any fixed finite set of indices j. -/
theorem omit_finite (D : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤
        ((((Finset.Icc 1 (s / 2)).filter fun j ↦ Irrational (beta (2*j))) \ D).card : ℝ) := by
  have hp : 0 < ε/2 := half_pos hε
  obtain ⟨N,hN⟩ := irrational_count (ε/2) hp
  have ht : Tendsto (fun s : ℕ => scale s) atTop atTop :=
    scale_top.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop ((D.card:ℝ)/(ε/2))))
  refine ⟨max N M,fun s hs he => ?_⟩
  have h := hN s (le_of_max_le_left hs) he
  have hD := (div_le_iff₀ hp).1 (hM s (le_of_max_le_right hs))
  let S := (Finset.Icc 1 (s / 2)).filter fun j ↦ Irrational (beta (2*j))
  have hc : (irrationalCount s : ℝ) ≤ ((S \ D).card:ℝ) + D.card := by
    change (S.card:ℝ) ≤ _
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := D))
  change _ ≤ ((S \ D).card:ℝ)
  linarith

/-- In particular one may start at β(2m+2) for any fixed m. -/
theorem omit_initial (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤
        (((Finset.Icc (m+1) (s / 2)).filter fun j ↦ Irrational (beta (2*j))).card : ℝ) := by
  obtain ⟨N,hN⟩ := omit_finite (Finset.range (m+1)) ε hε
  refine ⟨N,fun s hs he => (hN s hs he).trans ?_⟩
  apply Nat.cast_le.2
  refine Finset.card_le_card (s := ((Finset.Icc 1 (s / 2)).filter fun j ↦
    Irrational (beta (2*j))) \ Finset.range (m+1)) (t := ((Finset.Icc (m+1) (s / 2)).filter
      fun j ↦ Irrational (beta (2*j)))) ?_
  intro j hj
  obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hi,hirr⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨le_of_not_gt (fun h => hy (mem_range.mpr h)), (mem_Icc.mp hi).2⟩, hirr⟩

end AsymptoticBeta
