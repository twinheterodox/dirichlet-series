module

public import EvenBetaCounts.RowIntegrality
public import EvenBetaCounts.IntegralSeries

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

noncomputable def poleTaylor (x : ℚ) : Polynomial ℚ →+* PowerSeries ℚ :=
  coeToPowerSeries.ringHom.comp (taylorAlgHom x).toRingHom

theorem poleTaylor_apply (x : ℚ) (P : Polynomial ℚ) :
    poleTaylor x P = (↑(taylor x P) : PowerSeries ℚ) := rfl

theorem poleTaylor_C (x a : ℚ) : poleTaylor x (C a) = PowerSeries.C a := by
  rw [poleTaylor_apply, taylor_C, coe_C]

theorem poleTaylor_X (x : ℚ) : poleTaylor x X = PowerSeries.X + PowerSeries.C x := by
  rw [poleTaylor_apply, taylor_X, Polynomial.coe_add, coe_X, coe_C]

theorem poleTaylor_linear (x a : ℚ) :
    poleTaylor x (X + C a) = PowerSeries.X + PowerSeries.C (x+a) := by
  rw [map_add, poleTaylor_X, poleTaylor_C, add_assoc, ← map_add]

private theorem prod_nat_factorial (h : ℕ) : (∏ j ∈ range h, ((j:ℚ)+1)) = (h.factorial : ℚ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Product of the nonzero pole differences, before taking the pole order. -/
theorem pole_diff_product {n : ℕ} (i : Pole n) :
    (∏ k ∈ (univ : Finset (Pole n)).erase i, (polePoint i - polePoint k)) =
      4^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) := by
  let h := i.val
  have hi : h ≤ n := Nat.lt_succ_iff.mp i.isLt
  let f (k : ℕ) : ℚ := (k : ℚ) - h
  have H : (∏ k ∈ (univ : Finset (Pole n)).erase i, f k.val) =
      ∏ k ∈ (range (n+1)).erase h, f k := by
    refine prod_bij' (fun k : Pole n => fun _ ↦ k.val)
      (fun k hk ↦ (⟨k, mem_range.mp (mem_erase.mp hk).2⟩ : Pole n)) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      exact mem_erase.mpr ⟨fun e ↦ (mem_erase.mp hk).1 (Fin.ext e), mem_range.mpr k.isLt⟩
    · intro k hk
      exact mem_erase.mpr ⟨fun e ↦ (mem_erase.mp hk).1 (congrArg Fin.val e), mem_univ _⟩
    · intro k _; rfl
    · intro k _; rfl
    · intro k _; rfl
  have hsplit : (range (n+1)).erase h = range h ∪ Ico (h+1) (n+1) := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdis : Disjoint (range h) (Ico (h+1) (n+1)) := by
    apply disjoint_left.mpr
    intro k hk hki
    have := mem_range.mp hk
    have := (mem_Ico.mp hki).1
    omega
  have hf1 : (∏ k ∈ range h, f k) = (-1:ℚ)^h * (h.factorial:ℚ) := by
    calc
      _ = ∏ k ∈ range h, -(((h-1-k : ℕ):ℚ)+1) := by
        apply prod_congr rfl
        intro k hk
        have hh := mem_range.mp hk
        dsimp only [f]
        rw [Nat.cast_sub (show k ≤ h-1 by omega), Nat.cast_pred (show 0 < h by omega)]
        ring
      _ = _ := by
        rw [prod_neg, card_range, prod_range_reflect (fun k ↦ (k:ℚ)+1), prod_nat_factorial]
  have hf2 : (∏ k ∈ Ico (h+1) (n+1), f k) = ((n-h).factorial : ℚ) := by
    rw [prod_Ico_eq_prod_range, show n+1-(h+1) = n-h by omega, ← prod_nat_factorial]
    apply prod_congr rfl
    intro k _
    dsimp only [f]
    push_cast
    ring
  have hd (k : Pole n) : polePoint i - polePoint k = 4 * f k.val := by
    dsimp only [polePoint, f, h]
    ring
  simp only [hd, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]
  rw [H, hsplit, prod_union hdis, hf1, hf2]
  dsimp only [h]
  ring

noncomputable def normalizedPoleDen {n : ℕ} (i : Pole n) (S : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ (univ : Finset (Pole n)).erase i,
    (1 + PowerSeries.C ((polePoint i - polePoint k)⁻¹) * PowerSeries.X)^S

theorem normalizedPoleDen_constant {n : ℕ} (i : Pole n) (S : ℕ) :
    PowerSeries.constantCoeff (normalizedPoleDen i S) = 1 := by
  simp [normalizedPoleDen, map_prod, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]

private theorem difference_dvd_delta {n : ℕ} (i k : Pole n) (hk : k ≠ i) :
    ∃ z w : ℤ, (z : ℚ) = polePoint i - polePoint k ∧
      (4 * (Nat.lcmUpto n : ℚ)) = (z : ℚ)*(w : ℚ) := by
  have hi := Nat.lt_succ_iff.mp i.isLt
  have hkn := Nat.lt_succ_iff.mp k.isLt
  have hne : k.val ≠ i.val := fun e ↦ hk (Fin.ext e)
  have hd (a : ℕ) (hap : 1 ≤ a) (han : a ≤ n) : a ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hap,han⟩)
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨m, hm⟩ := hd (i.val-k.val) (by omega) (by omega)
    refine ⟨-4*((i.val-k.val:ℕ):ℤ), -(m:ℤ), ?_, ?_⟩
    · rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sub hl.le]
      unfold polePoint
      ring
    · rw [hm]
      push_cast
      ring
  · obtain ⟨m, hm⟩ := hd (k.val-i.val) (by omega) (by omega)
    refine ⟨4*((k.val-i.val:ℕ):ℤ), (m:ℤ), ?_, ?_⟩
    · rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sub hl.le]
      unfold polePoint
      ring
    · rw [hm]
      push_cast
      ring

theorem normalizedPoleDen_integral {n : ℕ} (i : Pole n) (S : ℕ) :
    IntegralAtScale (4 * (Nat.lcmUpto n : ℚ)) (normalizedPoleDen i S) := by
  apply IntegralAtScale.prod
  intro k hk
  have hne := (mem_erase.mp hk).1
  obtain ⟨z,w,hz,hw⟩ := difference_dvd_delta i k hne
  rw [← hz]
  apply IntegralAtScale.pow
  apply linear_factor_integralAtScale
  · intro h
    apply polePoint_injective n |>.ne hne.symm
    exact sub_eq_zero.mp (by rw [← hz, h, Int.cast_zero])
  · exact ⟨w, hw⟩

/-- Separate the constant product from the normalized unit denominator. -/
theorem poleTaylor_otherFactors {n S : ℕ} (i : Pole n) :
    poleTaylor (polePoint i) (otherPoleFactors polePoint S i) =
      PowerSeries.C ((4^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S) *
        normalizedPoleDen i S := by
  let K := (univ : Finset (Pole n)).erase i
  let z (k : Pole n) := polePoint i - polePoint k
  have hfac (k : Pole n) (hk : k ∈ K) :
      poleTaylor (polePoint i) (X - C (polePoint k)) =
        PowerSeries.C (z k) * (1 + PowerSeries.C ((z k)⁻¹) * PowerSeries.X) := by
    have hne : z k ≠ 0 := sub_ne_zero.mpr (polePoint_injective n |>.ne (mem_erase.mp hk).1.symm)
    rw [sub_eq_add_neg, ← map_neg, poleTaylor_linear, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hne, map_one, one_mul, add_comm]
    simp only [z, sub_eq_add_neg]
  unfold otherPoleFactors normalizedPoleDen poleFactor
  rw [map_prod]
  have he : (∏ k ∈ K, poleTaylor (polePoint i) ((X - C (polePoint k))^S)) =
      ∏ k ∈ K, (PowerSeries.C (z k) * (1 + PowerSeries.C ((z k)⁻¹) * PowerSeries.X))^S := by
    apply prod_congr rfl
    intro k hk
    rw [map_pow, hfac k hk]
  rw [he, prod_pow]
  simp only [prod_mul_distrib, ← map_prod, mul_pow, ← map_pow]
  rw [show (∏ k ∈ K, z k) = _ from pole_diff_product i, prod_pow]
  simp only [mul_pow, K, z]

end EvenBetaCounts
