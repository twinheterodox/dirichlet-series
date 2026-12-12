module

public import FifteenBeta.CertA.Pointwise

@[expose] public section

namespace BetaIrr.Fifteen.CertA
open Finset

def feasible (x : ℚ) (o : ℤ × ℤ) : Prop :=
  1 ≤ ⌊offset o x⌋ + ⌊x - offset o x⌋

instance (x : ℚ) (o : ℤ × ℤ) : Decidable (feasible x o) := by
  unfold feasible; infer_instance

def vals (x : ℚ) : Finset ℤ :=
  insert 0 ((candidates.toFinset.filter (feasible x)).image (fun o => f x (offset o x)))

def best (x : ℚ) := (vals x).max' (insert_nonempty ..)

def eStar (x : ℚ) : ℚ := best x - G * ⌊x⌋

theorem best_cases (x : ℚ) : best x = 0 ∨
    ∃ o ∈ candidates, feasible x o ∧ f x (offset o x) = best x := by
  have h : best x ∈ vals x := max'_mem ..
  simpa only [vals, mem_insert, mem_image, mem_filter, List.mem_toFinset, and_assoc] using h

theorem le_best (x y : ℚ) (hy : 0 ≤ y) (hx : y+1 ≤ x) : f x y ≤ best x := by
  obtain ⟨o,ho,hu,hf⟩ := reduce_to_jump x y hy hx
  apply hf.trans
  exact le_max' (vals x) _ (mem_insert_of_mem (mem_image.mpr
    ⟨o,mem_filter.mpr ⟨List.mem_toFinset.mpr ho,hu⟩,rfl⟩))

theorem prime_le (m p : ℕ) (hp : p.Prime) (hN : Arith.NN m < p^2) :
    (Arith.Esharp m p : ℝ) - (G : ℝ) * ((nOf m / p : ℕ) : ℝ) ≤
      ((eStar ((nOf m : ℚ) / p) : ℚ) : ℝ) := by
  have hp2 : p ≠ 2 := by rintro rfl; unfold Arith.NN at hN; omega
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hz : 0 ≤ best ((nOf m : ℚ) / p) := le_max' _ _ (mem_insert_self ..)
  have h : Arith.Esharp m p ≤ best ((nOf m : ℚ) / p) := by
    refine max_le hz (sup'_le _ _ ?_)
    intro k hk
    have hkn : (k : ℚ) ≤ nOf m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    split_ifs with hr
    · refine (sharp_at m p k (hp.odd_of_ne_two hp2)).trans ?_
      rcases hr with he | he
      · apply le_best _ _ (by positivity)
        have hh : (k:ℚ) + p ≤ nOf m := by exact_mod_cast he
        rw [← div_self hp0.ne', ← add_div]
        exact div_le_div_of_nonneg_right hh hp0.le
      · have hk1 : (1:ℚ) ≤ k / (p:ℚ) := (one_le_div hp0).mpr (by exact_mod_cast he)
        have ht := le_best ((nOf m:ℚ)/p) ((k:ℚ)/p-1) (by linarith)
          (by simpa using div_le_div_of_nonneg_right hkn hp0.le)
        simpa using (f_shift ((nOf m:ℚ)/p) ((k:ℚ)/p) (-1)).symm.le.trans
          (by simpa [sub_eq_add_neg] using ht)
    · exact hz
  have hfl : ⌊(nOf m : ℚ) / p⌋ = ((nOf m / p : ℕ) : ℤ) := by
    rw [Rat.floor_natCast_div_natCast]; push_cast; rfl
  rw [eStar, hfl]
  have hr : (Arith.Esharp m p : ℚ) - G * ((nOf m / p : ℕ) : ℚ) ≤
      (best ((nOf m:ℚ)/p) : ℚ) - G * (((nOf m / p : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact sub_le_sub (by exact_mod_cast h) le_rfl
  exact_mod_cast hr

end BetaIrr.Fifteen.CertA
