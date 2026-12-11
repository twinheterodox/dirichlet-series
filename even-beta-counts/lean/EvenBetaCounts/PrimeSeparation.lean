module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace EvenBetaCounts

open Filter

private theorem rat_padic_norm_le_one {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : a.den < p) :
    ‖(a : ℚ_[p])‖ ≤ 1 := by
  rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun h ↦ (Nat.ne_of_gt a.den_pos) (Nat.eq_zero_of_dvd_of_lt h ha))), div_one]
  exact Padic.norm_int_le_one a.num

private theorem rat_padic_norm_eq_one {p : ℕ} [Fact p.Prime] {a : ℚ}
    (ha : a.den < p) (hnum : a.num ≠ 0) (hsize : a.num.natAbs < p) :
    ‖(a : ℚ_[p])‖ = 1 := by
  rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun h ↦ (Nat.ne_of_gt a.den_pos) (Nat.eq_zero_of_dvd_of_lt h ha))), div_one,
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h ↦ hnum (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h hsize)))).symm

/-- Finite sums of terms in the open unit ball remain in that ball. -/
theorem padic_norm_sum_lt_one {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))))

/-- The residue class of the scaled rational constant cannot be canceled by
terms of strictly smaller p-adic norm. The fixed rational multipliers have
unit or smaller norm when the prime exceeds their denominators. -/
theorem frequently_nonzero_of_prime_separation {ι : Type*} (s : Finset ι)
    (q : ℕ → ℚ) (a : ℕ → ι → ℚ) (y : ι → ℚ) (hseed : q 1 ≠ 0) (tau P D : ℕ) (hD : D ≠ 0)
    (hq : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p ≡ 1 [MOD D] → ∃ u : ℚ_[p], ‖u‖ = 1 ∧
      ‖(p : ℚ_[p]) ^ tau * (q p : ℚ_[p]) - u * (q 1 : ℚ_[p])‖ < 1)
    (ha : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p ≡ 1 [MOD D] → ∀ i ∈ s,
      ‖(p : ℚ_[p]) ^ tau * (a p i : ℚ_[p])‖ < 1) :
    ∃ᶠ n in atTop, Odd n ∧ q n + ∑ i ∈ s, a n i * y i ≠ 0 := by
  classical
  refine frequently_atTop.mpr fun N ↦ ?_
  let M := ∑ i ∈ s, (y i).den
  obtain ⟨p, hprime, hp, hmod⟩ := Nat.exists_prime_gt_modEq_one
    (N + P + 3 + M + (q 1).den + (q 1).num.natAbs) hD
  let _ : Fact p.Prime := ⟨hprime⟩
  have hP : P ≤ p := by omega
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have hden (i : ι) (hi : i ∈ s) : (y i).den < p := by
    have hle : (y i).den ≤ M := Finset.single_le_sum (f := fun j ↦ (y j).den)
      (fun _ _ ↦ Nat.zero_le _) hi
    omega
  obtain ⟨u, hu, hdiff⟩ := hq p hP hmod
  have hunit : ‖u * (q 1 : ℚ_[p])‖ = 1 := by
    rw [norm_mul, hu, rat_padic_norm_eq_one (by omega) _ (by omega), mul_one]
    intro hnum
    exact hseed (by rw [← (q 1).num_div_den, hnum, Int.cast_zero, zero_div])
  refine ⟨p, by omega, hodd, ?_⟩
  intro hz
  have hc := congrArg (fun t : ℚ ↦ (p : ℚ_[p]) ^ tau * (t : ℚ_[p])) hz
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, mul_zero,
    mul_add, Finset.mul_sum, ← mul_assoc] at hc
  have hs : ‖∑ i ∈ s, ((p : ℚ_[p]) ^ tau * (a p i : ℚ_[p])) * (y i : ℚ_[p])‖ < 1 := by
    apply padic_norm_sum_lt_one
    intro i hi
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rat_padic_norm_le_one (hden i hi))).trans_lt
      (ha p hP hmod i hi)
  rw [← neg_eq_of_add_eq_zero_right hc, norm_neg] at hs
  have he : u * (q 1 : ℚ_[p]) = (p : ℚ_[p]) ^ tau * (q p : ℚ_[p]) -
    ((p : ℚ_[p]) ^ tau * (q p : ℚ_[p]) - u * (q 1 : ℚ_[p])) := by ring
  have hlt : ‖u * (q 1 : ℚ_[p])‖ < 1 := by
    rw [he, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt hs (by simpa only [norm_neg] using hdiff))
  rw [hunit] at hlt
  exact (lt_irrefl _ hlt)

end EvenBetaCounts
