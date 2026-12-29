module
public import Counts.Group
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Pool

structure Tests (l b : ℕ) where
  part : ℕ → Finset ℕ
  prime : ∀ i < l, primeSet (part i)
  above : ∀ i < l, Above b (part i)
  sep : ∀ i < l, ∀ j < l, i ≠ j → Disjoint (part i) (part j)

namespace Tests
variable {l b : ℕ}

def allPrimes (T : Tests l b) := (range l).biUnion T.part
def ready (T : Tests l b) (n : ℕ) := ∀ i < l, ∃ p ∈ T.part i, usable p n

theorem mem {T : Tests l b} {i p : ℕ} (hi : i < l) (hp : p ∈ T.part i) :
    p ∈ T.allPrimes := mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩

theorem small {T : Tests l b} {i p : ℕ} (hi : i < l) (hp : p ∈ T.part i) :
    p ≤ T.allPrimes.sup id := le_sup (f := id) (mem hi hp)

private theorem build {δ : ℝ} (h : 0 < δ) (b l : ℕ) :
    ∃ T : Tests l b, ∀ i < l, Rare δ (absent (T.part i)) := by
  induction l with
  | zero => exact ⟨⟨fun _ ↦ ∅,by simp,by simp,by simp⟩,by simp⟩
  | succ l ih =>
    obtain ⟨T, ht⟩ := ih
    obtain ⟨g,hg,ha,hr⟩ := group h (max b (T.allPrimes.sup id))
    let f := Function.update T.part l g
    have he : f l = g := Function.update_self _ _ _
    have he' : ∀ i < l, f i = T.part i := fun _ hi ↦ Function.update_of_ne hi.ne _ _
    have hd : ∀ i < l, Disjoint (T.part i) g := by
      intro i hi
      refine disjoint_left.mpr fun p hp hpg ↦ ?_
      have := small hi hp
      have := ha p hpg
      omega
    have hh : ∀ i < l+1, primeSet (f i) ∧ Above b (f i) ∧ Rare δ (absent (f i)) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · rw [he' _ h']; exact ⟨T.prime _ h', T.above _ h', ht _ h'⟩
      · rw [he]; exact ⟨hg,fun p hp ↦ lt_of_le_of_lt (le_max_left _ _) (ha p hp),hr⟩
    refine ⟨⟨f,fun i hi ↦ (hh i hi).1,fun i hi ↦ (hh i hi).2.1,?_⟩,
      fun i hi ↦ (hh i hi).2.2⟩
    intro i hi j hj hne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h'' | rfl
    · rw [he' _ h', he' _ h'']; exact T.sep _ h' _ h'' hne
    · rw [he' _ h',he]; exact hd i h'
    · rw [he, he' _ h'']; exact (hd j h'').symm
    · contradiction

theorem select {δ : ℝ} (h : 0 < δ) (b l : ℕ) :
    ∃ T : Tests l b, Rare δ (fun n ↦ ¬T.ready n) := by
  obtain ⟨T, ht⟩ := build (show 0 < δ / ((l:ℝ)+1) by positivity) b l
  refine ⟨T, (rare_finite (range l) (fun i ↦ absent (T.part i))
    (fun _ hi ↦ ht _ (mem_range.mp hi))).mono ?_ ?_⟩
  · intro n _ hn
    unfold ready at hn
    push Not at hn
    obtain ⟨i,hi,hp⟩ := hn
    exact ⟨i,mem_range.mpr hi,fun ⟨p,he,hh⟩ ↦ hp p he hh⟩
  · rw [card_range, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

theorem many {T : Tests l b} {n : ℕ} (hn : 0 < n) (h : T.ready n) :
    l ≤ #n.primeFactors := by
  choose p hp hu using h
  have hc : #(range l) ≤ #n.primeFactors := by
    refine card_le_card_of_injOn (fun i ↦ if hi : i < l then p i hi else 1) ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      simp only [dite_eq_left hi']
      exact Nat.mem_primeFactors.mpr ⟨T.prime i hi' _ (hp i hi'),(hu i hi').1,hn.ne'⟩
    · intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      simp only [dite_eq_left hi', dite_eq_left hj'] at he
      by_contra hne
      exact disjoint_left.mp (T.sep i hi' j hj' hne) (hp i hi') (he.symm ▸ hp j hj')
  rwa [card_range] at hc

end Tests

theorem few_factors {δ : ℝ} (h : 0 < δ) (l : ℕ) :
    Rare δ (fun n ↦ #n.primeFactors < l) := by
  obtain ⟨T,hT⟩ := Tests.select h 0 l
  exact hT.mono (fun _ hn hl hr ↦ (not_le.mpr hl) (Tests.many hn hr)) le_rfl

end Counts
