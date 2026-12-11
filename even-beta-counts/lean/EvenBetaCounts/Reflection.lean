module

public import EvenBetaCounts.Construction
public import EvenBetaCounts.PartialFractions

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

private theorem classes_reflect {d a : ℕ} (ha : a ∈ nonintegralClasses d) :
    d - a ∈ nonintegralClasses d := by
  simp only [nonintegralClasses, mem_filter, mem_Ico] at ha ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have h₁ := (Nat.coprime_sub_self_left ha.1.2.le).mpr ha.2.symm
  exact (Nat.coprime_sub_self_right (Nat.sub_le d a)).mp
    (by rwa [Nat.sub_sub_self ha.1.2.le] : (d-a).Coprime (d-(d-a)))

private theorem prod_classes_reflect (d : ℕ) (f : ℕ → ℚ) :
    (∏ a ∈ nonintegralClasses d, f (d-a)) = ∏ a ∈ nonintegralClasses d, f a := by
  refine prod_bij' (fun a _ ↦ d-a) (fun a _ ↦ d-a) (fun _ ↦ classes_reflect)
    (fun _ ↦ classes_reflect) ?_ ?_ (fun _ _ ↦ rfl)
  all_goals
    intro a ha
    exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp ha).1).2.le

/-- The integer factors reflect by `j ↦ Ln - j`. In the nonintegral
blocks the reflection also replaces `a` by `d-a`. -/
theorem numerator_reflect (B r n : ℕ) (t : ℚ) :
    (numerator B r n).eval (-4 * (n : ℚ) - t) = -(numerator B r n).eval t := by
  let l := (2*r+4)*n
  have hl : (l : ℚ) = (2 * (r : ℚ) + 4) * n := by dsimp [l]; push_cast; rfl
  have hle : Even l := (show Even (2*r+4) by rw [Nat.even_iff]; omega).mul_right n
  let z : ℚ := -4 * (n : ℚ) - t
  let f (u : ℚ) (j : ℕ) : ℚ := u + ((j : ℚ) - (r*n : ℕ))
  let g (u : ℚ) (d a j : ℕ) : ℚ := u + ((j : ℚ) + (a : ℚ) / d - (r*n : ℕ))
  have hI : (∏ j ∈ range (l+1), f z j) = -(∏ j ∈ range (l+1), f t j) := by
    calc
      _ = ∏ j ∈ range (l+1), -(f t (l+1-1-j)) := by
        apply prod_congr rfl
        intro j hj
        have hj' : j ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj)
        dsimp only [f, z]
        rw [Nat.add_sub_cancel, Nat.cast_sub hj', hl]
        push_cast
        ring
      _ = _ := by
        rw [prod_neg, card_range, prod_range_reflect]
        have ho : Odd (l+1) := by rw [Nat.odd_iff, Nat.even_iff] at *; omega
        rw [ho.neg_one_pow, neg_one_mul]
  have hN : (∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, ∏ j ∈ range l, g z d a j) =
      ∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, ∏ j ∈ range l, g t d a j := by
    apply prod_congr rfl
    intro d hd
    have hd₀ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hd).1; omega)
    calc
      _ = ∏ a ∈ nonintegralClasses d, ∏ j ∈ range l, g t d (d-a) j := by
        apply prod_congr rfl
        intro a ha
        have ha' : a ≤ d := (mem_Ico.mp (mem_filter.mp ha).1).2.le
        calc
          _ = ∏ j ∈ range l, -(g t d (d-a) (l-1-j)) := by
            apply prod_congr rfl
            intro j hj
            have hj₀ : j < l := mem_range.mp hj
            dsimp only [g, z]
            rw [Nat.cast_sub (by omega : j ≤ l-1), Nat.cast_sub (by omega : 1 ≤ l),
              Nat.cast_one, hl, Nat.cast_sub ha', sub_div, div_self hd₀]
            push_cast
            ring
          _ = _ := by rw [prod_neg, card_range, hle.neg_one_pow, one_mul, prod_range_reflect]
      _ = _ := prod_classes_reflect d (fun a ↦ ∏ j ∈ range l, g t d a j)
  simp only [numerator, eval_mul, eval_prod, eval_add, eval_X, eval_C]
  change (∏ j ∈ range (l+1), f z j) *
      (∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, ∏ j ∈ range l, g z d a j) =
    -((∏ j ∈ range (l+1), f t j) *
      (∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, ∏ j ∈ range l, g t d a j))
  rw [hI, hN, neg_mul]

/-- The denominator is invariant at odd indices. -/
theorem denominator_reflect {S n : ℕ} (hn : Odd n) (t : ℚ) :
    (denominator S n).eval (-4 * (n : ℚ) - t) = (denominator S n).eval t := by
  simp only [denominator, eval_prod, eval_pow, eval_add, eval_X, eval_C]
  let F (h : ℕ) := t + 4 * (h : ℚ)
  calc
    _ = ∏ h ∈ range (n+1), (-F (n+1-1-h))^S := by
      apply prod_congr rfl
      intro h hh
      dsimp only [F]
      rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hh))]
      congr 1
      ring
    _ = ∏ h ∈ range (n+1), ((-1 : ℚ)^S * (F (n+1-1-h))^S) := by
      apply prod_congr rfl
      intro h _
      rw [← mul_pow, neg_one_mul]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, ← pow_mul,
        prod_range_reflect (fun h ↦ F h ^ S)]
      have he : Even (n+1) := by
        have hh := Nat.odd_iff.mp hn
        rw [Nat.even_iff]
        omega
      rw [(he.mul_left S).neg_one_pow, one_mul]

theorem numerator_monic (B r n : ℕ) : (numerator B r n).Monic := by
  unfold numerator
  apply Monic.mul
  · exact monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)
  · exact monic_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _
      (fun _ _ ↦ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)))

theorem numerator_natDegree {B : ℕ} (hB : 0 < B) (r n : ℕ) :
    (numerator B r n).natDegree = totientSum B * (2*r+4)*n + 1 := by
  let l := (2*r+4)*n
  have hm (d a : ℕ) : (∏ j ∈ range l, (X + C ((j : ℚ) + (a : ℚ) / d - (r*n : ℕ)))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)
  unfold numerator
  rw [Monic.natDegree_mul (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _))
    (monic_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _ (fun a _ ↦ hm _ a)))]
  rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _),
    natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _ (fun a _ ↦ hm _ a))]
  simp only [natDegree_X_add_C, sum_const, Nat.nsmul_eq_mul, card_range, mul_one]
  have hd (d : ℕ) (hd : d ∈ Icc 2 B) :
      (∏ a ∈ nonintegralClasses d, ∏ j ∈ range l,
        (X + C ((j : ℚ) + (a : ℚ) / d - (r*n : ℕ)))).natDegree = d.totient * l := by
    rw [natDegree_prod_of_monic _ _ (fun a _ ↦ hm d a)]
    simp_rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _), natDegree_X_add_C]
    simp only [sum_const, Nat.nsmul_eq_mul, card_range, mul_one, nonintegralClasses_card (mem_Icc.mp hd).1]
  rw [sum_congr rfl hd, ← sum_mul]
  have ht : totientSum B = 1 + ∑ d ∈ Icc 2 B, d.totient := by
    unfold totientSum
    rw [show Icc 1 B = insert 1 (Icc 2 B) by ext d; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp), Nat.totient_one]
  rw [ht]
  dsimp only [l]
  ring

/-- Every pole contributes a linear factor of the numerator. -/
theorem pole_product_dvd_numerator {B : ℕ} (hB : 0 < B) (r n : ℕ) :
    (∏ h ∈ range (n+1), (X + C (4 * (h:ℚ)))) ∣ numerator B r n := by
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    have hne : -(4*(i:ℚ)) ≠ -(4*(j:ℚ)) := by
      intro h
      have hh : (i : ℚ) = j := by linarith
      exact hij (Nat.cast_injective hh)
    have hh := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    simpa only [C_neg, sub_neg_eq_add, Function.onFun] using hh
  · intro h hh
    have hhn := Nat.lt_succ_iff.mp (mem_range.mp hh)
    have he : r*n+4*h ≤ (2*r+4)*n := by
      have h4 := Nat.mul_le_mul_left 4 hhn
      nlinarith
    have H := numerator_eval_grid (b := 1) (j := r*n+4*h) (by decide) hB (by simpa using he)
    have hroot : (numerator B r n).IsRoot (-(4*(h:ℚ))) := by
      rw [IsRoot.def]
      have ht : ((r*n : ℕ) : ℚ) - ((r*n+4*h : ℕ) : ℚ) / (1 : ℕ) = -(4*(h:ℚ)) := by
        push_cast
        ring
      rwa [ht] at H
    simpa only [C_neg, sub_neg_eq_add] using dvd_iff_isRoot.mpr hroot

end EvenBetaCounts
