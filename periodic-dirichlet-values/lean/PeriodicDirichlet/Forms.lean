module

public import PeriodicDirichlet.Series
public import PeriodicDirichlet.Tails
public import AsymptoticBeta.LinearForms

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Filter BetaCommon
open scoped Topology
variable {D s q n : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ} {c : Table n s}

def entry (f : ZMod D → ℚ) (q : ℕ) (c : Table n s) (l : ℕ) : ℝ :=
  (f (l+1):ℝ) * (value c (sample q l):ℝ)

def linearForm (f : ZMod D → ℚ) (q : ℕ) (c : Table n s) : ℝ :=
  (correction f q c:ℝ) + ∑ j, ((∑ i, scaled q c i j : ℚ) : ℝ) * L f (ord j)

omit [NeZero D] in
theorem entry_sum (H : Family Q U f) (hq : q ∈ Q) (c : Table n s) (l : ℕ) :
    entry f q c l = ∑ i, ∑ j, (scaled q c i j : ℝ) * seriesTerm f (ord j) (i.val*q+l) := by
  simp only [entry,value,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (sample q l),← sample_shift (H.positive _ hq),sample,div_pow,
    div_div_eq_mul_div,scaled,seriesTerm,H.shift hq]
  push_cast
  ring

theorem main_limit (f : ZMod D → ℚ) (q : ℕ) (c : Table n s)
    (hz : ∀ j, ord j = 1 → ∑ i, c i j = 0) (j : Fin s) :
    Tendsto (fun N ↦ ((∑ i, scaled q c i j : ℚ) : ℝ) * ∑ l ∈ range N, seriesTerm f (ord j) l)
      atTop (𝓝 (((∑ i, scaled q c i j : ℚ) : ℝ) * L f (ord j))) := by
  by_cases h : ord j = 1
  · simp only [scaled,← sum_mul,hz j h,zero_mul,Rat.cast_zero]
    exact tendsto_const_nhds
  exact (series_limit f (show 2 ≤ ord j by have := ord_pos j;omega)).const_mul _

theorem form_limit (H : Family Q U f) (hq : q ∈ Q) (c : Table n s)
    (hz : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    Tendsto (fun N ↦ ∑ l ∈ range N, entry f q c l) atTop (𝓝 (linearForm f q c)) := by
  have hp (i : Pole n) (j : Fin s) :=
    (shift_diff f (ord_pos j) (i.val*q)).const_mul (scaled q c i j:ℝ)
  have hs := tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum univ fun j _ ↦ hp i j
  have hm := tendsto_finsetSum univ fun j _ ↦ main_limit f q c hz j
  have he : (∑ i, ∑ j, (scaled q c i j:ℝ) * (-∑ l ∈ range (i.val*q), seriesTerm f (ord j) l)) =
      (correction f q c:ℝ) := by
    simp only [correction,scaled,Rat.cast_neg,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_one,seriesTerm,mul_neg,sum_neg_distrib]
  rw [he] at hs
  refine (hs.add hm).congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [entry_sum H hq,mul_sub,sum_sub_distrib,Rat.cast_sum,sum_mul]
  rw [sum_comm (s := range N)]
  rw [sum_comm (s := univ) (t := univ) (f := fun (j : Fin s) (i : Pole n) ↦
    (scaled q c i j:ℝ) * ∑ l ∈ range N, seriesTerm f (ord j) l),sub_add_cancel]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm (s := range N)]
  simp only [mul_sum]

end PeriodicDirichlet
