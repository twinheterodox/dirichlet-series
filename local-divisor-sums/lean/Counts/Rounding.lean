module
public import Counts.Sample
public import Counts.Before
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

theorem draw_size {X : ℝ} (hx : 0 ≤ X) :
    2*⌊X⌋₊ ≤ ⌊2*X⌋₊ ∧ ⌊2*X⌋₊ ≤ 2*⌊X⌋₊ + 1 ∧
    ⌊X⌋₊ ≤ #(draws X) ∧ #(draws X) ≤ ⌊X⌋₊ + 1 := by
  have h1 : 2*⌊X⌋₊ ≤ ⌊2*X⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hx]
  have h2 : ⌊2*X⌋₊ < 2*⌊X⌋₊ + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one X]
  unfold draws
  rw [Nat.card_Ioc]
  omega

theorem prob_le (X : ℝ) (P : ℕ → Prop) : probability X P ≤ 1 := by
  change mass (draws X) P / _ ≤ _
  exact div_le_one_of_le₀ (mass_le _ _) (by positivity)

theorem prob_mul {X : ℝ} (hx : 0 ≤ X) (hk : 0 < ⌊X⌋₊) (P : ℕ → Prop) :
    probability X P * #(draws X) = mass (draws X) P := by
  have hd := hk.trans_le (draw_size hx).2.2.1
  exact div_mul_cancel₀ _ (by positivity)

theorem chance_mul {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) :
    chance m P * m = mass (Ioc m (2*m)) P := div_mul_cancel₀ _ (by positivity)

private theorem excess {s t E : Finset ℕ} {P Q : ℕ → Prop}
    (h : ∀ n ∈ s, P n → n ∈ t ∧ Q n ∨ n ∈ E) :
    mass s P ≤ mass t Q + #E := by
  unfold mass
  have hs : s.filter P ⊆ t.filter Q ∪ E := by
    intro x hx
    rw [mem_union, mem_filter]
    exact h _ (mem_filter.mp hx).1 (mem_filter.mp hx).2
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem round_lower {X : ℝ} (hx : 0 ≤ X) (hk : 0 < ⌊X⌋₊) {m : ℕ}
    (hm : ⌊X⌋₊ ≤ m) (hu : m ≤ ⌊X⌋₊+1) {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) :
    chance m P - 3 / ⌊X⌋₊ ≤ probability X Q := by
  have hs := draw_size hx
  have hc : mass (Ioc m (2*m)) P ≤ mass (draws X) Q + 2 := by
    apply (excess (E := Ioc (2*⌊X⌋₊) (2*m)) ?_).trans
    · gcongr
      exact_mod_cast (show #(Ioc (2*⌊X⌋₊) (2*m)) ≤ 2 by rw [Nat.card_Ioc]; omega)
    intro n hn hp
    by_cases hn' : n ≤ 2*⌊X⌋₊
    · exact Or.inl ⟨mem_Ioc.mpr ⟨hm.trans_lt (mem_Ioc.mp hn).1,hn'.trans hs.1⟩,h _ hp⟩
    · exact Or.inr (mem_Ioc.mpr ⟨lt_of_not_ge hn',(mem_Ioc.mp hn).2⟩)
  have hd : (#(draws X) : ℝ) ≤ ⌊X⌋₊ + 1 := by exact_mod_cast hs.2.2.2
  have hb : 0 ≤ probability X Q := by unfold probability; positivity
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  have he : chance m P * ⌊X⌋₊ ≤ chance m P * m :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (chance_nonneg _ _)
  rw [← chance_mul (hk.trans_le hm), ← prob_mul hx hk] at hc
  linarith [mul_le_mul_of_nonneg_left hd hb, prob_le X Q]

theorem round_upper {X : ℝ} (hx : 0 ≤ X) (hk : 0 < ⌊X⌋₊) (P : ℕ → Prop) :
    probability X P ≤ chance ⌊X⌋₊ P + 3 / ⌊X⌋₊ := by
  have hs := draw_size hx
  have hc : mass (draws X) P ≤ mass (Ioc ⌊X⌋₊ (2*⌊X⌋₊)) P + 3 := by
    apply (excess (E := Ioc (2*⌊X⌋₊) ⌊2*X⌋₊) ?_).trans
    · gcongr
      exact_mod_cast (show #(Ioc (2*⌊X⌋₊) ⌊2*X⌋₊) ≤ 3 by rw [Nat.card_Ioc]; omega)
    intro n hn hp
    by_cases hn' : n ≤ 2*⌊X⌋₊
    · exact Or.inl ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hn'⟩,hp⟩
    · exact Or.inr (mem_Ioc.mpr ⟨lt_of_not_ge hn',(mem_Ioc.mp hn).2⟩)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  rw [← chance_mul hk, ← prob_mul hx hk] at hc
  have hb : 0 ≤ probability X P := by unfold probability; positivity
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hs.2.2.1) hb]

end Counts
