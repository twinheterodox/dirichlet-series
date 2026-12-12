module

public import PeriodicDirichlet.Generator
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Filter
open scoped Topology
variable {D j : ℕ} [NeZero D]

def seriesTerm (f : ZMod D → ℚ) (j l : ℕ) := (f (l+1) : ℝ) / ((l:ℝ)+1)^j

theorem series_limit (f : ZMod D → ℚ) (hj : 2 ≤ j) :
    Tendsto (fun N ↦ ∑ l ∈ range N, seriesTerm f j l) atTop (𝓝 (L f j)) := by
  let g (n : ℕ) := (f n : ℝ) / (n:ℝ)^j
  obtain ⟨C,hC,hb⟩ := coeff_bound f
  have hs : Summable g := ((Real.summable_one_div_nat_pow.mpr
    (show 1 < j by omega)).mul_left C).of_norm_bounded fun n ↦ by
      simp only [g,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j),
        ← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (hb _) (by positivity)
  have he : seriesTerm f j = fun i ↦ g (i+1) := by
    funext i
    simp [seriesTerm,g]
  rw [he,L]
  change Tendsto _ _ (𝓝 (∑' i, g i))
  rw [← hs.sum_add_tsum_nat_add 1,sum_range_one,show g 0 = 0 by simp [g,show j ≠ 0 by omega],zero_add]
  exact ((summable_nat_add_iff 1).mpr hs).tendsto_sum_tsum_nat

theorem term_zero (f : ZMod D → ℚ) (hj : 0 < j) :
    Tendsto (seriesTerm f j) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := coeff_bound f
  have ht : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^j) atTop atTop :=
    (tendsto_pow_atTop hj.ne').comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  exact squeeze_zero_norm (fun i ↦ by
    rw [seriesTerm,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < ((i:ℝ)+1)^j)]
    exact div_le_div_of_nonneg_right (hb _) (by positivity))
      (tendsto_const_nhds.div_atTop ht)

theorem shift_diff (f : ZMod D → ℚ) (hj : 0 < j) (a : ℕ) :
    Tendsto (fun N ↦ (∑ l ∈ range N, seriesTerm f j (a+l)) -
      ∑ l ∈ range N, seriesTerm f j l) atTop (𝓝 (-∑ l ∈ range a, seriesTerm f j l)) := by
  let g := seriesTerm f j
  have hz : Tendsto (fun N ↦ ∑ l ∈ range a, g (N+l)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (range a) fun l _ ↦
      (term_zero f hj).comp (tendsto_add_atTop_nat l))
  have ht := hz.sub_const (∑ l ∈ range a, g l)
  rw [zero_sub] at ht
  refine ht.congr fun N ↦ ?_
  have he : ∑ l ∈ range (a+N), g l = ∑ l ∈ range (N+a), g l := by rw [add_comm]
  rw [sum_range_add,sum_range_add] at he
  change _ = (∑ l ∈ range N, g (a+l)) - ∑ l ∈ range N, g l
  linarith

end PeriodicDirichlet
