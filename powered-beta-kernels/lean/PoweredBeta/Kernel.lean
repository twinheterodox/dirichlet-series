module

public import PoweredBeta.LinearForms

@[expose] public section

namespace PoweredBeta

open Polynomial BetaCommon Finset
noncomputable section

/-- The 27 inner blocks. Eight full-width blocks require no extra factors. -/
def widths : Finset ℕ :=
  {1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}

theorem widths_card : widths.card = 27 := by decide
theorem widths_sum : ∑ k ∈ widths, k = 568 := by decide

/-- Coordinates use u = x - n, so the center of symmetry is u = -n. -/
def pair (n : ℕ) (z : ℚ) : Polynomial ℚ := (X + C (n : ℚ) - C z) * (X + C (n : ℚ) + C z)

/-- Fill the missing poles of each shortened block when writing the denominator
with uniform order 35. The full scale is n = 480d. -/
def filler (d : ℕ) : Polynomial ℚ :=
  ∏ k ∈ widths, ∏ j ∈ range (3*k*d), pair (480*d) (480*(d:ℚ) - 2*j)

/-- e = 1 includes the endpoints of the kernel, e = 0 gives the trimmed seed. -/
def numerator (d e : ℕ) : Polynomial ℚ :=
  (X + C ((480*d : ℕ) : ℚ)) *
    (∏ j ∈ range (800*d+e), pair (480*d) (2*(j:ℚ)+1))^3 * filler d

theorem pair_degree (n : ℕ) (z : ℚ) : (pair n z).natDegree ≤ 2 := by
  unfold pair
  rw [sub_eq_add_neg, add_assoc, add_assoc X (C (n:ℚ)) (C z), ← map_neg, ← map_add, ← map_add]
  exact natDegree_mul_le.trans (by rw [natDegree_X_add_C, natDegree_X_add_C])

theorem filler_degree (d : ℕ) : (filler d).natDegree ≤ 3408*d := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ k ∈ widths, 6*k*d := by
      refine sum_le_sum fun k _ ↦ (natDegree_prod_le _ _).trans ?_
      refine (sum_le_sum fun j _ ↦ pair_degree _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      exact le_of_eq (by ring)
    _ = _ := by rw [← sum_mul, ← mul_sum, widths_sum]; ring

theorem numerator_degree (d e : ℕ) :
    (numerator d e).natDegree ≤ 8208*d + 6*e + 1 := by
  have hz : (∏ j ∈ range (800*d+e), pair (480*d) (2*(j:ℚ)+1)).natDegree ≤
      (800*d+e)*2 := by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ ↦ pair_degree _ _).trans ?_)
    rw [sum_const, card_range, smul_eq_mul]
  unfold numerator
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le (filler_degree d)).trans ?_)
  rw [natDegree_X_add_C, natDegree_pow]
  omega

theorem expansion_exists {q d e : ℕ} (hq : 0 < q) (he : e ≤ 1) :
    ∃ c : Pole (480*d) → Fin (35*q) → ℚ, Expands (numerator d e ^ q) c := by
  apply exists_partial_fraction_numerators _ (polePoint_injective _)
  apply lt_of_le_of_lt degree_le_natDegree
  rw [natDegree_pow]
  have h : (numerator d e).natDegree < (480*d+1)*35 := by
    have := numerator_degree d e
    omega
  exact_mod_cast (show q * (numerator d e).natDegree < (480*d+1)*(35*q) from by
    rw [← mul_assoc, mul_comm _ q]
    exact Nat.mul_lt_mul_of_pos_left h hq)

theorem pair_symm (n : ℕ) (z : ℚ) :
    (pair n z).comp (C (-2*(n:ℚ)) - X) = pair n z := by
  simp only [pair, mul_comp, sub_comp, add_comp, X_comp, C_comp, map_mul, map_neg, map_ofNat]
  ring

theorem numerator_symm (d e q : ℕ) :
    (numerator d e ^ q).comp (C (-2*((480*d : ℕ):ℚ)) - X) =
      C ((-1 : ℚ)^(35*q)) * numerator d e ^ q := by
  let n := 480*d
  let g := (C (-2*(n:ℚ)) - X).compRingHom
  have hp (z : ℚ) : g (pair (480*d) z) = pair (480*d) z := pair_symm n z
  have hl : g (X + C ((480*d:ℕ) : ℚ)) = -(X + C ((480*d:ℕ) : ℚ)) := by
    change (X + C (n : ℚ)).comp _ = _
    rw [add_comp, X_comp, C_comp, map_mul, map_neg, map_ofNat]
    ring
  have hh : g (numerator d e) = -numerator d e := by
    simp only [numerator, filler, map_mul, map_prod, map_pow, hp, hl, neg_mul]
  change g _ = _
  rw [map_pow, hh, pow_mul, (show Odd 35 by decide).neg_one_pow, map_pow, map_neg, map_one,
    ← mul_pow, neg_one_mul]

end
end PoweredBeta
