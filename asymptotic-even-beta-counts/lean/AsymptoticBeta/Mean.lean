module

public import AsymptoticBeta.Euler
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Totient

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

/-- A finite approximation to the reciprocal totient ratio on multiples of 4.
The contribution from the prime 2 is accounted for separately. -/
def boost (P : Finset Nat.Primes) (n : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + if p.val ∣ n then 1 / ((p.val:ℝ) - 1) else 0)

def period (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, p.val

def density (P : Finset Nat.Primes) : ℝ := (∏ p ∈ P, densityFactor p) / 2

theorem period_pos (P : Finset Nat.Primes) : 0 < period P :=
  prod_pos fun p _ ↦ p.property.pos

theorem period_dvd {P : Finset Nat.Primes} {n : ℕ} :
    period P ∣ n ↔ ∀ p ∈ P, p.val ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun a : Nat.Primes ↦ a.val) hp).trans h
  intro h
  have t : (∏ q ∈ P.image (fun p : Nat.Primes ↦ p.val), q) ∣ n := by
    apply prod_primes_dvd
    · intro q hq
      obtain ⟨p, _, rfl⟩ := mem_image.mp hq
      exact p.property.prime
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact h p hp
  have inj : Function.Injective (fun p : Nat.Primes ↦ p.val) := fun _ _ e ↦ Subtype.ext e
  rw [prod_image inj.injOn] at t
  exact t

theorem boost_pos (P : Finset Nat.Primes) (n : ℕ) : 0 < boost P n := by
  apply prod_pos
  intro p _
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  split_ifs <;> positivity

theorem boost_add (P : Finset Nat.Primes) (n k : ℕ) :
    boost P (n + k * period P) = boost P n := by
  unfold boost
  refine prod_congr rfl fun p hp ↦ ?_
  simp only [Nat.dvd_add_left (dvd_mul_of_dvd_right (period_dvd.mp (dvd_refl (period P)) p hp) k)]

theorem weight_sum (P Q : Finset Nat.Primes) (h : Q ⊆ P) :
    ∑ n ∈ Icc 1 (period P), (if period Q ∣ n then (1:ℝ) else 0) =
      (period P : ℝ) / period Q := by
  have hd : period Q ∣ period P := prod_dvd_prod_of_subset Q P (fun p ↦ p.val) h
  have hp := period_pos Q
  have hc : ((Icc 1 (period P)).filter (period Q ∣ ·)).card = period P / period Q := by
    rw [← show (Icc 1 (period P / period Q)).card = period P / period Q by simp [Nat.card_Icc]]
    refine card_bij' (fun a _ ↦ a / period Q) (fun a _ ↦ a * period Q) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, had⟩ := mem_filter.mp ha
      obtain ⟨ha, hak⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha had) hp, Nat.div_le_div_right hak⟩
    · intro a ha
      obtain ⟨ha, hak⟩ := mem_Icc.mp ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hp, (Nat.le_div_iff_mul_le hp).mp hak⟩,
        dvd_mul_left _ _⟩
    · intro a ha
      exact Nat.div_mul_cancel (mem_filter.mp ha).2
    · intro a _
      exact Nat.mul_div_cancel a hp
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hc, Nat.cast_div hd (by positivity)]

theorem boost_expansion (Q : Finset Nat.Primes) (n : ℕ) :
    (∏ p ∈ Q, if p.val ∣ n then 1 / ((p.val:ℝ) - 1) else 0) =
      (if period Q ∣ n then (1:ℝ) else 0) * ∏ p ∈ Q, 1 / ((p.val:ℝ) - 1) := by
  split_ifs with h
  · rw [one_mul]
    exact prod_congr rfl fun p hp ↦ ite_eq_left (period_dvd.mp h p hp)
  · rw [period_dvd] at h
    push Not at h
    obtain ⟨p, hp, hn⟩ := h
    rw [zero_mul]
    exact prod_eq_zero hp (ite_eq_right hn)

theorem mean_boost (P : Finset Nat.Primes) :
    ∑ n ∈ Icc 1 (period P), boost P n = (period P : ℝ) * (2 * density P) := by
  have hs : 2 * density P = ∏ p ∈ P, (1 + 1 / ((p.val:ℝ) * (p.val - 1 : ℝ))) := by
    unfold density densityFactor
    ring
  simp only [boost, prod_one_add, boost_expansion]
  rw [sum_comm, hs, prod_one_add, mul_sum]
  refine sum_congr rfl fun Q hQ ↦ ?_
  rw [← sum_mul, weight_sum P Q (mem_powerset.mp hQ)]
  simp only [one_div, period, Nat.cast_prod, mul_inv, prod_inv_distrib, prod_mul_distrib]
  ring

end AsymptoticBeta
