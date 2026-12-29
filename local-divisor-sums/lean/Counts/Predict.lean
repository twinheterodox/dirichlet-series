module
public import Counts.Window
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

namespace Prediction

def prefixOf (A : Set ℕ) (k : ℕ) := {d ∈ range k | d ∈ A}

def target (H u v : ℕ) : ℤ := (count ordinary u : ℤ) + sign u * ((H + 1 : ℤ) * (v + 1 : ℤ))

def possible (H k i : ℕ) (S : Finset ℕ) (v : ℕ) : Prop :=
  ∃ A, prefixOf A k = S ∧ (count A (i+1) : ℤ) = target H (i+1) v

variable {H k u i : ℕ}

private theorem tail_card (hu : u ≤ k*H) :
    #{d ∈ u.divisors | k ≤ d} ≤ H := by
  have inj : ∀ d ∈ u.divisors, u / (u / d) = d := fun d h ↦
    Nat.div_div_self (Nat.dvd_of_mem_divisors h) (Nat.ne_zero_of_mem_divisors h)
  rw [← show #(Icc 1 H) = H by simp]
  apply card_le_card_of_injOn (u / ·)
  · intro d hd
    obtain ⟨hd, hle⟩ := mem_filter.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    apply mem_Icc.mpr
    refine ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)), Nat.le_of_mul_le_mul_left ?_ hpos⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    simpa using hu.trans (Nat.mul_le_mul_right _ hle)
  · intro a ha b hb h
    change u / a = u / b at h
    rw [← inj a (mem_filter.mp ha).1, ← inj b (mem_filter.mp hb).1, h]

private theorem counts_close {A B : Set ℕ} (hu : u ≤ k*H)
    (he : prefixOf A k = prefixOf B k) : count A u ≤ count B u + H := by
  have hs : {d ∈ u.divisors | d ∈ A} ⊆
      {d ∈ u.divisors | d ∈ B} ∪ {d ∈ u.divisors | k ≤ d} := by
    intro d hd
    obtain ⟨hd, ha⟩ := mem_filter.mp hd
    rcases lt_or_ge d k with h | h
    · have hh : d ∈ prefixOf A k := mem_filter.mpr ⟨mem_range.mpr h,ha⟩
      rw [he] at hh
      exact mem_union_left _ (mem_filter.mpr ⟨hd,(mem_filter.mp hh).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (tail_card hu) _))

/-- Two extensions of one recorded prefix cannot predict distinct values. -/
theorem unique (hi : i+1 ≤ k*H) {S : Finset ℕ} {v w : ℕ}
    (hv : possible H k i S v) (hw : possible H k i S w) : v = w := by
  obtain ⟨A, ha, he⟩ := hv
  obtain ⟨B, hb, hf⟩ := hw
  have le : (count A (i+1) : ℤ) ≤ count B (i+1) + (H : ℤ) := by
    exact_mod_cast counts_close hi (ha.trans hb.symm)
  have ge : (count B (i+1) : ℤ) ≤ count A (i+1) + (H : ℤ) := by
    exact_mod_cast counts_close hi (hb.trans ha.symm)
  rw [he, hf, target, target] at le ge
  rcases sign_cases (i+1) with hs | hs <;> rw [hs] at le ge <;>
    rcases lt_trichotomy v w with h | h | h
  all_goals first | assumption | (have : (v:ℤ)+1 ≤ w := (by omega); nlinarith) |
    (have : (w:ℤ)+1 ≤ v := (by omega); nlinarith)

end Prediction
end Counts
