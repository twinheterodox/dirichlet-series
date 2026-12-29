module
public import Counts.Fixed
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

/-- A match on all large-prime deletions forces membership in the gate,
apart from the controlled exceptional set. -/
theorem forced {A : Set ℕ} {k i n d : ℕ}
    (hi : i = k ∨ i = k+1) (hl : cut (i+1) ≤ n) (hr : n < cut (i+2))
    (he : ¬exceptional k A n) (hd : d ∈ Icc 1 3) (hdn : d ∣ n)
    (hm : ∀ p : ℕ, p.Prime → 3 < p → p ∣ n/d →
      count A (n/d/p) = table correction (n/d/p)) : (gate i).hit (n/d) := by
  by_contra hg
  have good : ¬(layer i).fail (n/d) :=
    fun hf ↦ he ⟨i, mem_Icc.mpr (by omega), Or.inr (Or.inl ⟨d,hd,hdn,hf⟩)⟩
  obtain ⟨p,hp,h3,hb,hpn,hpaint⟩ := (layer i).access _ hg good
  have hd' := mem_Icc.mp hd
  have hmul := Nat.mul_le_mul hd'.2 hb
  have hp' : 0 < d*p := Nat.mul_pos hd'.1 hp.pos
  have hdv : d*p ∣ n := (Nat.dvd_div_iff_mul_dvd hdn).mp hpn
  let u := n/(d*p)
  have hlo : cut i ≤ u := by
    unfold u
    rw [Nat.le_div_iff_mul_le hp', mul_comm]
    exact (Nat.mul_le_mul_right _ (hmul.trans (Nat.le_add_right _ 3))).trans
      ((cut_space i).trans hl)
  have hu : 0 < u := lt_of_lt_of_le (by omega) ((cut_growth i).trans hlo)
  let j := index u
  have hj : i ≤ j := index_lower hlo
  have hj' : j ≤ i+1 := index_upper hu ((Nat.div_le_self _ _).trans_lt hr)
  have hjc : j = i ∨ j = i+1 := by omega
  have hrad : d*p ≤ radius j := by
    unfold radius
    rcases hjc with h|h <;> rw [h]
    · exact hmul.trans (Nat.le_add_right _ _)
    · exact hmul.trans (Nat.le_add_left _ _)
  have safe : ¬risk (size j) A u :=
    fun h ↦ he ⟨j,mem_Icc.mpr (by omega),Or.inr
      (Or.inr ⟨d*p,mem_Icc.mpr ⟨hp',hrad⟩,hdv,h⟩)⟩
  rw [Nat.div_div_eq_div_mul] at hpaint
  have painted : (layer j).paint u ∨ (layer (j-1)).paint u := by
    rcases hjc with h|h <;> rw [h]
    · exact Or.inl hpaint
    · exact Or.inr hpaint
  have hc : correction u = adjust (size j) u :=
    ite_eq_left ⟨painted,le_of_not_gt (fun h ↦ safe (Or.inl h))⟩
  have hh := hm p hp h3 hpn
  rw [Nat.div_div_eq_div_mul] at hh
  exact safe (Or.inr (predicted_of_match admissible hu hc hh))

theorem split_draw {k n : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3)) :
    ∃ i, (i = k ∨ i = k+1) ∧ cut (i+1) ≤ n ∧ n < cut (i+2) := by
  by_cases h : n < cut (k+2)
  · exact ⟨k,Or.inl rfl,hl,h⟩
  · exact ⟨k+1,Or.inr rfl,le_of_not_gt h,hr⟩

theorem first_forced {A : Set ℕ} {k i n r : ℕ}
    (hi : i = k ∨ i = k+1) (hl : cut (i+1) ≤ n) (hr : n < cut (i+2))
    (he : ¬exceptional k A n) (h : fits (table correction) A r n) (h1 : 1 ≤ r) :
    (gate i).hit n := by
  simpa only [Nat.div_one] using forced hi hl hr he (d := 1) (by simp) (one_dvd _)
    (fun p hp _ hd ↦ by simp only [Nat.div_one] at hd ⊢; exact h.2.1 h1 p hp hd)

theorem single_upper {A : Set ℕ} {k n : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3))
    (he : ¬exceptional k A n) (h : fits (table correction) A 1 n) :
    (gate k).hit n := by
  obtain ⟨i,hi,h1,h2⟩ := split_draw hl hr
  exact gate_nested (show k ≤ i by omega) _ (first_forced hi h1 h2 he h le_rfl)

theorem pair_upper {A : Set ℕ} {k n : ℕ} (hl : cut (k+1) ≤ n) (hr : n < cut (k+3))
    (h : fits (table correction) A 2 n) : exceptional k A n := by
  by_contra he
  obtain ⟨i,hi,h1,h2⟩ := split_draw hl hr
  obtain ⟨d,hd,hdn,hg⟩ := (gate i).exitBy n (first_forced hi h1 h2 he h (by decide))
  have hdp : Nat.Prime d := by rcases hd with rfl|rfl <;> decide
  apply hg
  apply forced hi h1 h2 he (mem_Icc.mpr (by omega)) hdn
  intro p hp h3 hpn
  rw [Nat.div_div_eq_div_mul]
  exact h.2.2 le_rfl d p hdp hp (by omega) ((Nat.dvd_div_iff_mul_dvd hdn).mp hpn)

end Counts
