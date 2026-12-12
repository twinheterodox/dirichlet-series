module

public import ShiftedEvenBeta.LinearForms
public import ShiftedEvenBeta.CoefficientIntegrality
public import BetaCommon.GroupedIntegrality

@[expose] public section

namespace ShiftedEvenBeta

open Finset Polynomial BetaCommon

def clearing (s n : ℕ) := (2 * n.lcmUpto)^s

theorem clearing_pos (s n : ℕ) : 0 < clearing s n := by
  have := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  unfold clearing
  positivity

variable {B m a n b : ℕ} {W : Polynomial ℤ} {c : Pole n → Fin a → ℚ}

theorem derived_integral (hdeg : 5 * (m * oddTotientSum B) < a)
    (hc : IsPoleExpansion B m a n (W.map (Int.castRingHom ℚ)) c)
    (i : Pole n) (j : Fin a) :
    ∃ z : ℤ, (z : ℚ) = (2 * (n.lcmUpto : ℚ))^j.val * derived m c i j := by
  obtain ⟨z, hz⟩ := poleExpansion_coeff_integral hdeg W hc i j
  refine ⟨((order m j - 1).choose (m-1) : ℤ) * z, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hz, derived, mul_left_comm]

theorem rho_integral (hm : Odd m) (hdeg : 5 * (m * oddTotientSum B) < a)
    (hc : IsPoleExpansion B m a n (W.map (Int.castRingHom ℚ)) c)
    {r : ℕ} (hr : r ∈ indices m (a+m-1)) :
    ∃ z : ℤ, (z : ℚ) = (clearing (a+m-1) n : ℚ) * rho m c (2*r) := by
  obtain ⟨j, hj⟩ := order_of_mem hm.pos hr
  rw [← hj, rho_order hm.pos]
  apply integral_mul_sum
  intro i _
  obtain ⟨z, hz⟩ := derived_integral hdeg hc i j
  refine ⟨(-1 : ℤ)^i.val * ((2 * (n.lcmUpto : ℤ))^order m j * z), ?_⟩
  have he : order m j + j.val = a+m-1 := by unfold order; have := hm.pos; omega
  unfold clearing
  push_cast
  rw [hz, ← mul_assoc _ _ (derived m c i j), ← pow_add, he]
  ring

/-- The negative grid point from a finite correction sum lies in the
zero interval. It gives a relation among all the pole groups. -/
theorem grouped_zero (hm : Odd m) (hb : Odd b) (hbB : b ≤ 2*B-1)
    {P : Polynomial ℚ} (hc : IsPoleExpansion B m a n P c)
    (h : Pole n) {l : ℕ} (hl : l < h.val*b) :
    ∑ k : Pole n, ∑ j : Fin a, derived m c k j /
      (gridPoint b l + 2*((k.val:ℚ) - h.val))^order m j = 0 := by
  have hn : h.val ≤ n := Nat.le_of_lt_succ h.isLt
  have hnb := Nat.mul_le_mul_right b hn
  let v := 4*n*b + 2*h.val*b - (2*l+1)
  have ht : 4*n*b = 4*(n*b) := Nat.mul_assoc _ _ _
  have hu : 2*h.val*b = 2*(h.val*b) := Nat.mul_assoc _ _ _
  have hv : Odd v := by unfold v; rw [Nat.odd_iff]; omega
  have hlt : v < 5*n*(2*b) := by
    rw [show 5*n*(2*b) = 10*(n*b) by ring]
    unfold v
    omega
  have he : 4*n - (v : ℚ)/b = gridPoint b l - 2*h.val := by
    have := hb.pos
    unfold v gridPoint
    rw [Nat.cast_sub (by omega : 2*l+1 ≤ 4*n*b + 2*h.val*b)]
    push_cast
    field_simp
    ring
  have hz := valueAt_grid_zero hm hc hb hbB hv hlt
  rw [he] at hz
  rw [← hz]
  apply sum_congr rfl
  intro k _
  rw [show gridPoint b l + 2*((k.val:ℚ) - h.val) =
      gridPoint b l - 2*h.val - polePoint k by unfold polePoint; ring]

theorem group_integral (hm : Odd m) (hb : Odd b) (hbB : b ≤ 2*B-1)
    (hdeg : 5 * (m * oddTotientSum B) < a)
    (hc : IsPoleExpansion B m a n (W.map (Int.castRingHom ℚ)) c)
    (h : Pole n) {l : ℕ} (hl : l < h.val*b) :
    ∃ z : ℤ, (z : ℚ) = (clearing (a+m-1) n : ℚ) * ∑ j : Fin a,
      derived m c h j / (gridPoint b l)^order m j := by
  let A (k : ℕ) (j : Fin a) := if hk : k < n+1 then derived m c ⟨k,hk⟩ j else 0
  have hi (k : ℕ) (hk : k ≤ n) (j : Fin a) (_ : j ∈ univ) :
      ∃ z : ℤ, (z : ℚ) = ((2 : ℕ) * (n.lcmUpto : ℚ))^(a+m-1-order m j) * A k j := by
    have hk' : k < n+1 := by omega
    rw [show a+m-1-order m j = j.val by unfold order; have := hm.pos; omega]
    simpa only [A, dite_eq_left hk', Nat.cast_ofNat] using derived_integral hdeg hc ⟨k,hk'⟩ j
  have hz : ∑ k ∈ range (n+1), ∑ j : Fin a, A k j /
      (gridPoint b l + ((2 : ℕ) : ℚ)*((k:ℚ) - h.val))^order m j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin a, A k j /
      (gridPoint b l + ((2 : ℕ) : ℚ)*((k:ℚ) - h.val))^order m j)]
    simpa only [A, dite_eq_left (Fin.isLt _), Nat.cast_ofNat] using grouped_zero hm hb hbB hc h hl
  have H := grouped_pole_integral 2 (Nat.le_of_lt_succ h.isLt) univ (order m)
    (fun j _ ↦ (order_bounds hm.pos j).2) _ A hi hz
  simpa only [clearing, A, dite_eq_left h.isLt, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using H

theorem rowConstant_groups (m b : ℕ) (c : Pole n → Fin a → ℚ) :
    rowConstant m b c = -∑ h, (-1 : ℚ)^h.val * ∑ l ∈ range (h.val*b), (-1 : ℚ)^l *
        ∑ j : Fin a, derived m c h j / (gridPoint b l)^order m j := by
  unfold rowConstant
  congr 1
  apply sum_congr rfl
  intro h _
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [gridPoint, div_pow, div_div_eq_mul_div]
  ring

theorem rowConstant_integral (hm : Odd m) (hb : Odd b) (hbB : b ≤ 2*B-1)
    (hdeg : 5 * (m * oddTotientSum B) < a)
    (hc : IsPoleExpansion B m a n (W.map (Int.castRingHom ℚ)) c) :
    ∃ z : ℤ, (z : ℚ) = (clearing (a+m-1) n : ℚ) * rowConstant m b c := by
  rw [rowConstant_groups, mul_neg]
  suffices H : ∃ z : ℤ, (z : ℚ) = (clearing (a+m-1) n : ℚ) *
      ∑ h, (-1 : ℚ)^h.val * ∑ l ∈ range (h.val*b), (-1 : ℚ)^l *
        ∑ j : Fin a, derived m c h j / (gridPoint b l)^order m j by
    obtain ⟨z, hz⟩ := H
    exact ⟨-z, by rw [Int.cast_neg, hz]⟩
  apply integral_mul_sum
  intro h _
  rw [mul_sum]
  apply integral_mul_sum
  intro l hl
  obtain ⟨z,hz⟩ := group_integral hm hb hbB hdeg hc h (mem_range.mp hl)
  refine ⟨(-1:ℤ)^h.val * ((-1:ℤ)^l * z), ?_⟩
  push_cast
  rw [hz]
  ring

end ShiftedEvenBeta
