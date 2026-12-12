module

public import PoweredBeta.Bound.Pointwise

@[expose] public section

namespace BetaIrr.I3.Bound
open Finset

def vals (x : ℚ) : Finset ℤ :=
  insert 0 (candidates.toFinset.image (fun o => f x (offset o x)))

def best (x : ℚ) := (vals x).max' (insert_nonempty ..)

def eStar (x : ℚ) : ℚ := best x - G * ⌊x⌋

theorem best_cases (x : ℚ) : best x = 0 ∨
    ∃ o ∈ candidates, f x (offset o x) = best x := by
  have h : best x ∈ vals x := max'_mem ..
  simpa only [vals, mem_insert, mem_image, List.mem_toFinset] using h

theorem le_best (x y : ℚ) : f x y ≤ best x := by
  obtain ⟨o,ho,hf⟩ := reduce_to_jump x y
  apply hf.trans
  exact le_max' (vals x) _ (mem_insert_of_mem (mem_image.mpr
    ⟨o,List.mem_toFinset.mpr ho,rfl⟩))

theorem prime_le (m p : ℕ) (hp : p.Prime) (hN : Arith.NN m < p^2) :
    (Arith.Esharp m p : ℝ) - (G : ℝ) * ((nOf m / p : ℕ) : ℝ) ≤
      ((eStar ((nOf m : ℚ) / p) : ℚ) : ℝ) := by
  have hp2 : p ≠ 2 := by rintro rfl; unfold Arith.NN at hN; omega
  have h : Arith.Esharp m p ≤ best ((nOf m : ℚ) / p) := by
    refine sup'_le _ _ ?_
    intro k _
    exact (sharp_at m p k (hp.odd_of_ne_two hp2)).trans (le_best _ _)
  have hfl : ⌊(nOf m : ℚ) / p⌋ = ((nOf m / p : ℕ) : ℤ) := by
    rw [Rat.floor_natCast_div_natCast]; push_cast; rfl
  rw [eStar, hfl]
  have hr : (Arith.Esharp m p : ℚ) - G * ((nOf m / p : ℕ) : ℚ) ≤
      (best ((nOf m:ℚ)/p) : ℚ) - G * (((nOf m / p : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact sub_le_sub (by exact_mod_cast h) le_rfl
  exact_mod_cast hr

end BetaIrr.I3.Bound
