module

public import BetaRecovery.FixedData

@[expose] public section
noncomputable section
namespace BetaRecovery
open Polynomial Finset

theorem block_monic (q a : ℕ) : (block q a).Monic :=
  (monic_X_add_C _).pow _

theorem den_eq {a : ℕ} (ha : a ∈ range 481) (q : ℕ) :
    denom q = block q a * rest q a := (mul_prod_erase _ _ ha).symm

theorem block_coprime (q : ℕ) {a b : ℕ} (hne : a ≠ b) :
    IsCoprime (block q a) (block q b) := by
  have hab : (a:ℚ) ≠ b := by exact_mod_cast hne
  have h : IsUnit (-((a:ℚ)+1/2) - -((b:ℚ)+1/2)) := by
    rw [isUnit_iff_ne_zero, sub_ne_zero, ne_eq, neg_inj, add_left_inj]
    exact hab
  apply IsCoprime.pow
  simpa only [map_neg, sub_neg_eq_add, linear] using isCoprime_X_sub_C_of_isUnit_sub h

theorem upper (a : ℕ) : B a ≤ 35 := by
  have h : kappas.card = 27 := by decide
  exact Nat.add_le_add_left (le_trans (card_filter_le _ _) (le_of_eq h)) 8

theorem interior (a : ℕ) (h : a ∈ Icc 138 342) : B a = 35 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  have h : ∀ k ∈ kappas, k ≤ 46 := by decide
  unfold B
  rw [filter_eq_self.mpr (by intro k hk; specialize h k hk; omega)]
  decide

theorem num_small (q : ℕ) (hq : 0 < q) : (numerator^q).natDegree < (denom q).natDegree := by
  have hdeg : numerator.natDegree ≤ 4807 := by
    refine natDegree_mul_le.trans (Nat.add_le_add (b := 1) (d := 4806) ?_ ?_)
    · apply (natDegree_add_le ..).trans
      exact max_le ((natDegree_C_mul_le ..).trans (le_of_eq natDegree_X)) (by simp)
    · rw [natDegree_pow]
      change 3 * _ ≤ 3 * 1602
      apply Nat.mul_le_mul_left
      refine (natDegree_prod_le ..).trans ?_
      simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]
  have hsub : Icc 138 342 ⊆ range 481 := fun a ha =>
    mem_range.mpr ((mem_Icc.mp ha).2.trans_lt (by decide))
  have hlow : 7175*q ≤ (denom q).natDegree := by
    rw [denom, natDegree_prod_of_monic _ _ (fun a _ => block_monic q a)]
    calc
      _ = ∑ _a ∈ Icc 138 342, q * 35 := by
        rw [sum_const, Nat.card_Icc, smul_eq_mul]
        ring
      _ = ∑ a ∈ Icc 138 342, (block q a).natDegree := by
        apply sum_congr rfl
        intro a ha
        simp only [block, linear, natDegree_pow, natDegree_X_add_C, mul_one, interior a ha]
      _ ≤ _ := sum_le_sum_of_subset hsub
  rw [natDegree_pow]
  apply lt_of_lt_of_le _ hlow
  rw [mul_comm 7175]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hdeg (by decide)) hq

theorem part_small (q : ℕ) (hq : 0 < q) (c : ℕ → ℕ → ℚ) (a : ℕ) :
    (localPart q c a).natDegree < (block q a).natDegree := by
  have h : 0 < q*B a := Nat.mul_pos hq (by unfold B; omega)
  simp only [block, linear, natDegree_pow, natDegree_X_add_C, mul_one]
  apply lt_of_le_of_lt (b := q*B a - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_pow, linear, natDegree_X_add_C, mul_one]
  omega

theorem assemble (q : ℕ) (hq : 0 < q) (c : ℕ → ℕ → ℚ) (hc : localData q c) :
    numerator^q = ∑ a ∈ range 481, localPart q c a * rest q a := by
  let t := fun a => localPart q c a * rest q a
  have dvd : denom q ∣ numerator^q - ∑ a ∈ range 481, t a := by
    apply prod_dvd_of_coprime (fun _ _ _ _ h => block_coprime q h)
    intro a ha
    rw [← add_sum_erase _ _ ha, ← sub_sub]
    refine dvd_sub (hc a ha).1 (Finset.dvd_sum ?_)
    intro b hb
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨(ne_of_mem_erase hb).symm,ha⟩)) _
  have hd := num_small q hq
  have small : (∑ a ∈ range 481, t a).natDegree ≤ (denom q).natDegree - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro a ha
    rw [den_eq ha, natDegree_mul (block_monic q a).ne_zero
      (show rest q a ≠ 0 from prod_ne_zero_iff.mpr (fun b _ => (block_monic q b).ne_zero))]
    apply natDegree_mul_le.trans
    have := part_small q hq c a
    omega
  apply sub_eq_zero.mp
  by_contra hne
  exact (not_lt_of_ge (natDegree_le_of_dvd dvd hne))
    ((natDegree_sub_le ..).trans_lt (max_lt hd (by omega)))

end BetaRecovery
