module

public import EvenBetaCounts.RowValues
public import EvenBetaCounts.GroupedIntegrality

@[expose] public section

namespace EvenBetaCounts

open Finset Polynomial

theorem integral_mul_sum {ι : Type*} (t : Finset ι) (d : ℚ) (f : ι → ℚ)
    (hf : ∀ i ∈ t, ∃ z : ℤ, (z : ℚ) = d * f i) :
    ∃ z : ℤ, (z : ℚ) = d * ∑ i ∈ t, f i := by
  classical
  let g (i : ι) : ℤ := if h : i ∈ t then (hf i h).choose else 0
  refine ⟨∑ i ∈ t, g i, ?_⟩
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show g i = (hf i hi).choose from dite_eq_left hi]
  exact (hf i hi).choose_spec

private theorem ratCastHom_id : Rat.castHom ℚ = RingHom.id ℚ := by ext; exact Rat.cast_id _

theorem eval_grid_zero {B r S n b l h : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    (hle : l ≤ 4*b*h) (hh : h ≤ n) (hlodd : Odd l)
    {W : Polynomial ℚ} {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) :
    ∑ k : Pole n, ∑ j : Fin S,
      c k j / ((l : ℚ)/b + 4*((k.val : ℚ)-h)) ^ (S-j.val) = 0 := by
  let x : ℚ := (l : ℚ)/b - 4*h
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hne (i : Pole n) : x - (polePoint i : ℚ) ≠ 0 := by
    intro he
    change (l : ℚ)/b - 4*h - (-4*(i.val : ℚ)) = 0 at he
    have ht : (l : ℚ)/b = 4*(h : ℚ) - 4*i.val := by linarith only [he]
    have ht' := (div_eq_iff hbq).mp ht
    have hInt : (l : ℤ) = (4*(h:ℤ)-4*(i.val:ℤ))*(b:ℤ) := by exact_mod_cast ht'
    have hd : (2 : ℤ) ∣ (l : ℤ) := ⟨2*((h:ℤ)-i.val)*b, by rw [hInt]; ring⟩
    exact hlodd.not_two_dvd_nat (Int.natCast_dvd_natCast.mp hd)
  have hval := poleExpansion_eval hc x hne
  simp only [ratCastHom_id, eval₂_id, Rat.cast_id, polePoint] at hval
  let k := r*n*b + 4*h*b-l
  have hk : k ≤ (2*r+4)*n*b := by
    have H := Nat.mul_le_mul_right (4*b) hh
    dsimp only [k]
    nlinarith only [H, Nat.sub_le (r*n*b + 4*h*b) l, Nat.zero_le (r*n*b)]
  have hp := numerator_eval_grid hb hbB hk
  have he : ((r*n : ℕ) : ℚ) - (k : ℚ)/b = x := by
    dsimp only [k, x]
    have hle' : l ≤ 4*h*b := by simpa only [Nat.mul_assoc, Nat.mul_comm b h] using hle
    rw [Nat.cast_sub (by omega : l ≤ r*n*b+4*h*b)]
    push_cast
    field_simp
    ring
  rw [he] at hp
  rw [hp, mul_zero, zero_div] at hval
  rw [hval]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 2
  dsimp only [x]
  ring

theorem pole_order_sum {S n : ℕ} (c : Pole n → Fin S → ℚ) (h : Pole n) (x : ℚ) :
    (∑ j : Fin S, c h j / x^(S-j.val)) = ∑ i ∈ Icc 1 S, poleCoeff c i h / x^i := by
  let jOf (i : ℕ) (hi : i ∈ Icc 1 S) : Fin S := ⟨S-i, by have := mem_Icc.mp hi; omega⟩
  refine sum_bij' (fun j _ ↦ S-j.val) jOf ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact mem_Icc.mpr ⟨by have := j.isLt; omega, Nat.sub_le ..⟩
  · intro i _
    exact mem_univ _
  · intro j _
    apply Fin.ext
    dsimp [jOf]
    have := j.isLt
    omega
  · intro i hi
    dsimp [jOf]
    exact Nat.sub_sub_self (mem_Icc.mp hi).2
  · intro j _
    rw [poleCoeff_at_order]

private theorem numerator_zero_for_grouping {B r S n b l h : ℕ}
    (hb : 0 < b) (hbB : b ≤ B) (hle : l ≤ 4*b*h) (hh : h ≤ n) (hlodd : Odd l)
    {W : Polynomial ℚ} {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) :
    ∑ k ∈ range (n+1), ∑ i ∈ Icc 1 S,
      (if hk : k < n+1 then poleCoeff c i ⟨k,hk⟩ else 0) /
        ((l : ℚ)/b + 4*((k : ℚ)-h)) ^ i = 0 := by
  let F (k : ℕ) := ∑ i ∈ Icc 1 S, (if hk : k < n+1 then poleCoeff c i ⟨k,hk⟩ else 0) /
    ((l : ℚ)/b + 4*((k : ℚ)-h)) ^ i
  have he := eval_grid_zero hb hbB hle hh hlodd hc
  change ∑ k ∈ range (n+1), F k = 0
  rw [← Fin.sum_univ_eq_sum_range F]
  rw [← he]
  apply sum_congr rfl
  intro k _
  simp only [F, k.isLt, dite_eq_left]
  exact (pole_order_sum c k _).symm

/-- Given the local coefficient bounds, the numerator zeros clear the grouped constant. -/
theorem rowConstant_integral {B r S n b : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    {W : Polynomial ℚ} {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c)
    (hcoeff : ∀ h j, ∃ z : ℤ, (z : ℚ) = (4 * Nat.lcmUpto n : ℚ)^j.val * c h j) :
    ∃ z : ℤ, (z : ℚ) = (4 * Nat.lcmUpto n : ℚ)^S * rowConstant b c := by
  let D : ℚ := 4 * Nat.lcmUpto n
  let a (k i : ℕ) := if hk : k < n+1 then poleCoeff c i ⟨k,hk⟩ else 0
  have ha (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i ∈ Icc 1 S) :
      ∃ z : ℤ, (z : ℚ) = D^(S-i) * a k i := by
    dsimp only [a]
    have hk' : k < n+1 := Nat.lt_succ_iff.mpr hk
    have hip : 0 < i ∧ i ≤ S := mem_Icc.mp hi
    rw [dite_eq_left hk', poleCoeff, dite_eq_left hip]
    exact hcoeff ⟨k,hk'⟩ ⟨S-i, by omega⟩
  have hg (h : Pole n) (l : ℕ) (hle : l ≤ 4*b*h.val) (ho : Odd l) :
      ∃ z : ℤ, (z : ℚ) = D^S * ∑ j : Fin S, c h j / ((l : ℚ)/b)^(S-j.val) := by
    rw [pole_order_sum]
    have hzero := numerator_zero_for_grouping hb hbB hle (Nat.lt_succ_iff.mp h.isLt) ho hc
    have H := grouped_pole_integral (Nat.lt_succ_iff.mp h.isLt) ((l : ℚ)/b) a ha hzero
    simpa only [a, h.isLt, dite_eq_left] using H
  have H (h : Pole n) : ∃ z : ℤ, (z : ℚ) = D^S * ∑ k ∈ range (h.val*b),
      ((∑ j : Fin S, c h j / (((4*k+1 : ℕ):ℚ)/b)^(S-j.val)) -
       (∑ j : Fin S, c h j / (((4*k+3 : ℕ):ℚ)/b)^(S-j.val))) := by
    apply integral_mul_sum
    intro k hk
    have hk' := mem_range.mp hk
    have hmul : 4*(k+1) ≤ 4*(h.val*b) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk')
    obtain ⟨z, hz⟩ := hg h (4*k+1) (by nlinarith) (by rw [Nat.odd_iff]; omega)
    obtain ⟨w, hw⟩ := hg h (4*k+3) (by nlinarith) (by rw [Nat.odd_iff]; omega)
    exact ⟨z-w, by rw [Int.cast_sub, hz, hw, mul_sub]⟩
  obtain ⟨z, hz⟩ := integral_mul_sum univ (D^S) _ (fun h _ ↦ H h)
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, hz]
  unfold rowConstant packetConstant
  rw [mul_neg]
  congr 2
  apply sum_congr rfl
  intro h _
  simp only [← sum_sub_distrib]
  rw [sum_comm (s := range (h.val*b)) (t := (univ : Finset (Fin S)))]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast
  rw [div_pow, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
  ring

end EvenBetaCounts
