module

public import AsymptoticBeta.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

def steps (P : Finset Nat.Primes) (B : ℝ) (n : ℕ) : ℕ :=
  ⌊B * boost P n / (2 * period P)⌋₊

abbrev Address := Σ _ : ℕ, ℕ

def addresses (P : Finset Nat.Primes) (B : ℝ) : Finset Address :=
  (Icc 1 (period P)).sigma fun n ↦ range (steps P B n)

def denominator (P : Finset Nat.Primes) (x : Address) : ℕ :=
  4 * (x.1 + x.2 * period P)

def grids (P : Finset Nat.Primes) (B : ℝ) := (addresses P B).image (denominator P)

theorem mem_addresses {P : Finset Nat.Primes} {B : ℝ} {x : Address} :
    x ∈ addresses P B ↔ (1 ≤ x.1 ∧ x.1 ≤ period P) ∧ x.2 < steps P B x.1 := by
  simp [addresses]

theorem denominator_inj (P : Finset Nat.Primes) (B : ℝ) :
    Set.InjOn (denominator P) (addresses P B) := by
  rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
  obtain ⟨⟨hi,hi'⟩,_⟩ := mem_addresses.mp hi
  obtain ⟨⟨hj,hj'⟩,_⟩ := mem_addresses.mp hj
  simp only [denominator] at he
  change 1 ≤ i at hi
  change i ≤ period P at hi'
  change 1 ≤ j at hj
  change j ≤ period P at hj'
  rcases lt_trichotomy k l with h|rfl|h
  · have ht := Nat.mul_le_mul_right (period P) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at ht
    omega
  · have : i = j := by omega
    rw [this]
  · have ht := Nat.mul_le_mul_right (period P) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at ht
    omega

theorem grids_bound {P : Finset Nat.Primes} (hP : two ∉ P) {B : ℝ} (hB : 0 ≤ B)
    {q : ℕ} (hq : q ∈ grids P B) :
    0 < q ∧ 4 ∣ q ∧ (Nat.totient q : ℝ) ≤ B := by
  obtain ⟨⟨n,k⟩,hx,rfl⟩ := mem_image.mp hq
  simp only [mem_addresses] at hx
  have hm := period_pos P
  obtain ⟨⟨hn,hn'⟩,hk⟩ := hx
  have hpos : 0 < n + k * period P := Nat.add_pos_left hn _
  refine ⟨Nat.mul_pos (by decide) hpos, dvd_mul_right _ _, ?_⟩
  refine (totient_bound hP hpos).trans ?_
  rw [boost_add, div_le_iff₀ (boost_pos P n)]
  have hb := boost_pos P n
  have ht : (↑(k + 1) : ℝ) ≤ B * boost P n / (2 * period P) :=
    le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
  replace ht := (le_div_iff₀ (by positivity)).mp ht
  push_cast at ht ⊢
  linarith [show (n : ℝ) ≤ period P by exact_mod_cast hn']

theorem grids_card_lower (P : Finset Nat.Primes) (B : ℝ) :
    B * density P - period P ≤ ((grids P B).card : ℝ) := by
  have hm := period_pos P
  rw [grids, card_image_of_injOn (denominator_inj P B), addresses, card_sigma]
  simp only [card_range, Nat.cast_sum]
  calc
    _ = ∑ n ∈ Icc 1 (period P), (B * boost P n / (2 * period P) - 1) := by
      simp only [div_eq_mul_inv]
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, mean_boost, sum_const, nsmul_eq_mul]
      simp only [Nat.card_Icc, Nat.add_sub_cancel, mul_one]
      field_simp
    _ ≤ _ := sum_le_sum fun n _ ↦ (Nat.sub_one_lt_floor _).le

theorem steps_bound (P : Finset Nat.Primes) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (steps P B n : ℝ) * (2 * period P) ≤ B * boost P n := by
  have hp := period_pos P
  have hb := boost_pos P n
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem grids_card_upper (P : Finset Nat.Primes) {B : ℝ} (hB : 0 ≤ B) :
    ((grids P B).card : ℝ) ≤ B * density P := by
  have hp := period_pos P
  rw [grids, card_image_of_injOn (denominator_inj P B), addresses, card_sigma]
  simp only [card_range, Nat.cast_sum]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * period P by positivity)
  rw [sum_mul]
  refine (sum_le_sum (fun n _ ↦ steps_bound P hB n)).trans_eq ?_
  rw [← mul_sum, mean_boost]
  ring

theorem block_bound {P : Finset Nat.Primes} (hP : two ∉ P) {B : ℝ} (hB : 0 ≤ B)
    {n : ℕ} (hn : n ∈ Icc 1 (period P)) :
    ∑ k ∈ range (steps P B n), (Nat.totient (4 * (n + k * period P)) : ℝ)
      ≤ B / 2 * ((steps P B n:ℝ) + 1) := by
  have h₁ := (mem_Icc.mp hn).1
  have h₂ : (n:ℝ) ≤ period P := by exact_mod_cast (mem_Icc.mp hn).2
  have h₃ := boost_pos P n
  have hsum (r : ℕ) : ∑ k ∈ range r, ((k:ℝ)+1) = r * ((r:ℝ)+1)/2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  calc
    _ ≤ ∑ k ∈ range (steps P B n), (2 * period P / boost P n) * ((k:ℝ)+1) := by
      refine sum_le_sum fun k _ ↦ (totient_bound hP (Nat.add_pos_left h₁ _)).trans ?_
      rw [boost_add, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ h₃.le
      push_cast
      linarith
    _ ≤ _ := by
      rw [← mul_sum, hsum, div_mul_eq_mul_div, div_le_iff₀ h₃]
      nlinarith [mul_le_mul_of_nonneg_right (steps_bound P hB n)
        (show (0:ℝ) ≤ (steps P B n:ℝ)+1 by positivity)]

theorem grids_totient {P : Finset Nat.Primes} (hP : two ∉ P) {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ grids P B, (Nat.totient q : ℝ) ≤ B / 2 * (B * density P + period P) := by
  have hcard := grids_card_upper P hB
  rw [grids, card_image_of_injOn (denominator_inj P B), addresses, card_sigma] at hcard
  simp only [card_range, Nat.cast_sum] at hcard
  rw [grids, sum_image (denominator_inj P B), addresses, sum_sigma]
  refine (sum_le_sum (fun n hn ↦ block_bound hP hB hn)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  simp only [Nat.card_Icc, Nat.add_sub_cancel, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hcard _) (by positivity)

end AsymptoticBeta
