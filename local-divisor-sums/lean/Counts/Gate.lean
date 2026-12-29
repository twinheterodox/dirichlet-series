module
public import Counts.Rare
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real

def targetRate := exp (-1)
theorem rate_pos : 0 < targetRate := exp_pos _

def Stable (P : ℕ → Prop) (p : ℕ) := ∀ n, P (p*n) ↔ P n

structure Gate where
  hit : ℕ → Prop
  period : ℕ
  pos : 0 < period
  periodic : Function.Periodic hit period
  keep : ∀ p, Nat.Prime p → 3 < p → ∀ n, hit (p*n) → hit n
  exitBy : ∀ n, hit n → ∃ d, (d = 2 ∨ d = 3) ∧ d ∣ n ∧ ¬hit (n/d)
  bound : ℕ
  large : ∀ p, Nat.Prime p → bound < p → Stable hit p

def Gate.density (G : Gate) := freq G.period G.hit

def baseGate (n : ℕ) : Prop :=
  (8 ∣ n ∧ ¬16 ∣ n) ∨ (2 ∣ n ∧ ¬4 ∣ n ∧ ¬(3 ∣ n ∧ ¬9 ∣ n)) ∨
    (¬2 ∣ n ∧ 3 ∣ n ∧ ¬9 ∣ n)

theorem base_stable {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) : Stable baseGate p := by
  have h2 := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h3 := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have h4 : Nat.Coprime 4 p := h2.pow_left 2
  have h8 : Nat.Coprime 8 p := h2.pow_left 3
  have h9 : Nat.Coprime 9 p := h3.pow_left 2
  have h16 : Nat.Coprime 16 p := h2.pow_left 4
  intro n
  simp only [baseGate, h2.dvd_mul_left, h4.dvd_mul_left, h8.dvd_mul_left,
    h16.dvd_mul_left, h3.dvd_mul_left, h9.dvd_mul_left]

theorem base_exit (n : ℕ) (h : baseGate n) :
    ∃ d, (d = 2 ∨ d = 3) ∧ d ∣ n ∧ ¬baseGate (n/d) := by
  rcases h with h | h | h
  · exact ⟨2, .inl rfl, by omega, by unfold baseGate; omega⟩
  · exact ⟨2, .inl rfl, h.1, by unfold baseGate; omega⟩
  · exact ⟨3, .inr rfl, h.2.1, by unfold baseGate; omega⟩

def firstGate : Gate where
  hit := baseGate
  period := 144
  pos := by decide
  periodic := fun n ↦ by unfold baseGate; apply propext; omega
  keep := fun _ hp h n ↦ (base_stable hp h n).mp
  exitBy := base_exit
  bound := 3
  large := fun _ hp h ↦ base_stable hp h

instance (n : ℕ) : Decidable (baseGate n) := by unfold baseGate; infer_instance

theorem base_card : #{n ∈ Icc 1 144 | baseGate n} = 53 := by decide

theorem firstGate_rate : targetRate ≤ firstGate.density := by
  have he : firstGate.density = 53/144 := by
    unfold Gate.density freq mass
    have e : {n ∈ Icc 1 firstGate.period | firstGate.hit n} = {n ∈ Icc 1 144 | baseGate n} := by
      ext n; rw [mem_filter, mem_filter]; rfl
    rw [e, show firstGate.period = 144 from rfl]
    rw [base_card]
    norm_num
  rw [targetRate, exp_neg, he, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith [exp_one_gt_d9]

end Counts
