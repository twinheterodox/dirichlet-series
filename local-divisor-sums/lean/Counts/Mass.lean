module
public import Counts.Capacity
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

def mass (s : Finset ℕ) (P : ℕ → Prop) : ℝ := #{n ∈ s | P n}

theorem mass_sum (s : Finset ℕ) (P : ℕ → Prop) :
    mass s P = ∑ n ∈ s, if P n then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [mass]

theorem mass_nonneg (s : Finset ℕ) (P : ℕ → Prop) : 0 ≤ mass s P := by
  unfold mass; positivity

theorem mass_le (s : Finset ℕ) (P : ℕ → Prop) : mass s P ≤ s.card := by
  unfold mass; exact_mod_cast card_filter_le _ _

variable {s t : Finset ℕ} {P Q : ℕ → Prop}

theorem mass_mono (h : ∀ n ∈ s, P n → Q n) : mass s P ≤ mass s Q := by
  unfold mass
  exact_mod_cast card_le_card (fun _ he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, h _ (mem_filter.mp he).1 (mem_filter.mp he).2⟩)

theorem mass_or (s : Finset ℕ) (P Q : ℕ → Prop) :
    mass s (fun n ↦ P n ∨ Q n) ≤ mass s P + mass s Q := by
  simp only [mass_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ ↦ by split_ifs <;> norm_num; tauto

theorem mass_cover {ι : Type*} {T : Finset ι} (R : ι → ℕ → Prop)
    (h : ∀ n ∈ s, P n → ∃ i ∈ T, R i n) :
    mass s P ≤ ∑ i ∈ T, mass s (R i) := by
  simp only [mass_sum]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun n hn ↦ ?_
  split
  next hp =>
    obtain ⟨i, hi, he⟩ := h n hn hp
    exact le_trans (by simp [he] : (1:ℝ) ≤ if R i n then 1 else 0)
      (single_le_sum (f := fun j ↦ if R j n then (1 : ℝ) else 0) (by intros; split <;> simp) hi)
  next => exact sum_nonneg fun _ _ ↦ by split <;> simp

theorem mass_inj {f : ℕ → ℕ} (h : ∀ n ∈ s, P n → f n ∈ t)
    (hi : ∀ n ∈ s, P n → ∀ m ∈ s, P m → f n = f m → n = m) :
    mass s P ≤ t.card := by
  unfold mass
  exact_mod_cast card_le_card_of_injOn f
    (fun a ha ↦ h a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    (fun a ha b hb ↦ hi a (mem_filter.mp ha).1 (mem_filter.mp ha).2 b
      (mem_filter.mp hb).1 (mem_filter.mp hb).2)

theorem chance_mass (X : ℕ) (P : ℕ → Prop) : chance X P = mass (Ioc X (2*X)) P / X := rfl

end Counts
