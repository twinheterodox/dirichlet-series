module
public import Mathlib
@[expose] public section

/-! Moving the first nonzero index to one. Group the divisors of a n
according to the part not supplied by a. -/
noncomputable section
open Finset
namespace MobiusGap

def Pair (f g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors, g d

def First (a : ℕ) (g : ℕ → ℂ) : Prop :=
  0 < a ∧ g a ≠ 0 ∧ ∀ n, 0 < n → n < a → g n = 0

variable {f g : ℕ → ℂ} {a n : ℕ}

theorem Pair.first (hf : Pair f g) (ha : First a g) : First a f := by
  refine ⟨ha.1,?_,?_⟩
  · rw [hf _ ha.1,sum_eq_single_of_mem a (Nat.mem_divisors.mpr ⟨dvd_rfl,ha.1.ne'⟩)]
    · exact ha.2.1
    · intro d hd hda
      exact ha.2.2 d (Nat.pos_of_mem_divisors hd)
        ((Nat.le_of_dvd ha.1 (Nat.mem_divisors.mp hd).1).lt_of_ne hda)
  · intro m hm hm'
    rw [hf _ hm]
    exact sum_eq_zero fun d hd => ha.2.2 d (Nat.pos_of_mem_divisors hd)
      (lt_of_le_of_lt (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1) hm')

def shrink (a v : ℕ) := v / v.gcd a

theorem shrink_dvd {v : ℕ} (ha : 0 < a) :
    shrink a v ∣ n ↔ v ∣ a * n := by
  rw [shrink,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left v a) (Nat.gcd_pos_of_pos_right v ha)]
  exact dvd_gcd_mul_iff_dvd_mul

def grouped (a : ℕ) (g : ℕ → ℂ) (b : ℕ) : ℂ :=
  ∑ v ∈ (a*b).divisors with shrink a v = b, g v

theorem Pair.scale (hf : Pair f g) (ha : 0 < a) :
    Pair (fun n => f (a*n)) (grouped a g) := by
  intro n hn
  have maps : ∀ v ∈ (a*n).divisors, shrink a v ∈ n.divisors := by
    intro v hv
    exact Nat.mem_divisors.mpr ⟨(shrink_dvd ha).mpr (Nat.mem_divisors.mp hv).1,hn.ne'⟩
  change f (a*n) = _
  rw [hf _ (Nat.mul_pos ha hn),← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro b hb
  unfold grouped
  congr 1
  ext v
  simp only [mem_filter,Nat.mem_divisors]
  refine ⟨fun h => ⟨⟨(shrink_dvd ha).mp (dvd_of_eq h.2),mul_ne_zero ha.ne' (Nat.pos_of_mem_divisors hb).ne'⟩,h.2⟩,fun h => ⟨⟨?_,mul_ne_zero ha.ne' hn.ne'⟩,h.2⟩⟩
  exact dvd_trans h.1.1 (Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hb).1)

theorem Pair.start (hf : Pair f g) (ha : First a g) : grouped a g 1 ≠ 0 := by
  have h := hf.scale ha.1 1 one_pos
  simp only [Nat.mul_one,Nat.divisors_one,sum_singleton] at h
  rw [← h]
  exact (hf.first ha).2.1

theorem grouped_witness (g : ℕ → ℂ) {b : ℕ} (hn : grouped a g b ≠ 0) :
    ∃ v, 0 < v ∧ v ≤ a*b ∧ g v ≠ 0 ∧ shrink a v = b := by
  obtain ⟨v,hv,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  exact ⟨v,Nat.pos_of_mem_divisors h₁,Nat.le_of_dvd (Nat.mem_divisors.mp h₁).2.bot_lt (Nat.mem_divisors.mp h₁).1,h,h₂⟩

end MobiusGap
