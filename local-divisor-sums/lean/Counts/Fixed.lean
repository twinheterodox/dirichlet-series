module
public import Counts.Cutoff
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

/-- A fixed correction sequence. The choice of scale uses only the row number. -/
def correction (u : ℕ) :=
  if ((layer (index u)).paint u ∨ (layer (index u - 1)).paint u) ∧
      limitSize (size (index u)) ≤ #u.primeFactors
  then adjust (size (index u)) u else 0

theorem admissible : allowed correction := by
  intro u
  unfold correction
  split
  · rename_i h
    intro _
    have hh := h.2
    have := (adjust_bound (size_pos (index u)) u).2
    unfold limitSize threshold at hh
    unfold threshold
    omega
  · simp

theorem short_match {k n d : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3))
    (he : ¬exceptional k ordinary n) (hd : d ∈ Icc 1 3) (hdn : d ∣ n) :
    count ordinary (n/d) = table correction (n/d) := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hd
  have hc : cut k ≤ n / d := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hq).trans ((cut_triple k).trans hl)
  have hk := index_lower hc
  have hj : index (n/d) ≤ k+2 :=
    index_upper (lt_of_lt_of_le (lt_of_lt_of_le (by omega) (cut_growth k)) hc)
      ((Nat.div_le_self _ _).trans_lt hr)
  have no (j : ℕ) (h : j ∈ nearby k) : ¬(layer j).paint (n/d) :=
    fun e ↦ he ⟨j,h,Or.inl ⟨d,hd,hdn,e⟩⟩
  apply matches_zero
  unfold correction
  exact ite_eq_right fun h ↦ h.1.elim (no _ (mem_Icc.mpr (by omega))) (no _ (mem_Icc.mpr (by omega)))

theorem direct_match {k n : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3))
    (he : ¬exceptional k ordinary n) : fits (table correction) ordinary 0 n := by
  have h := short_match hl hr he (d := 1) (by simp) (one_dvd _)
  simpa [fits] using h

theorem single_match {k n : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3))
    (he : ¬exceptional k ordinary n) (hg : (gate (k+2)).hit n) :
    fits (table correction) ordinary 1 n := by
  refine ⟨(direct_match hl hr he).1,?_,by simp⟩
  intro _ p hp hd
  by_cases h : p ≤ 3
  · exact short_match hl hr he (mem_Icc.mpr ⟨hp.pos,h⟩) hd
  have hn : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le (by omega) (cut_growth (k+1))) hl
  have hj : index (n/p) ≤ k+2 :=
    index_upper (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) ((Nat.div_le_self _ _).trans_lt hr)
  have hh : (gate (k+2)).hit (n/p) :=
    (gate (k+2)).keep p hp (by omega) _ (by rwa [Nat.mul_div_cancel' hd])
  have no (j : ℕ) (hj' : j ≤ k+2) : ¬(layer j).paint (n/p) :=
    fun e ↦ (layer j).outside _ e (gate_nested hj' _ hh)
  apply matches_zero
  unfold correction
  exact ite_eq_right fun e ↦ e.1.elim (no _ hj) (no _ (by omega))

end Counts
