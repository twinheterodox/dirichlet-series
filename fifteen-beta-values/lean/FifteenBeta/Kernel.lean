module

public import PoweredBeta.Kernel

@[expose] public section

namespace FifteenBeta

open PoweredBeta (Pole Expands pair pair_degree pair_symm polePoint_injective)

open Polynomial BetaCommon Finset
noncomputable section

/-- The inner blocks leave the two endpoints with multiplicity one. -/
def widths : Finset ℕ := Icc 1 30

theorem widths_card : widths.card = 30 := by decide
theorem widths_sum : ∑ k ∈ widths, k = 465 := by decide

/-- Fill the missing poles of each shortened block when writing the denominator
with uniform order 31. The full scale is n = 96d. -/
def filler (d : ℕ) : Polynomial ℚ :=
  ∏ k ∈ widths, ∏ j ∈ range (k*d), pair (96*d) (96*(d:ℚ) - 2*j)

/-- e = 1 includes the endpoints of the kernel, e = 0 gives the trimmed seed. -/
def numerator (d e : ℕ) : Polynomial ℚ :=
  (X + C ((96*d : ℕ) : ℚ)) *
    (∏ j ∈ range (120*d+e), pair (96*d) (2*(j:ℚ)+1))^3 * filler d

theorem filler_degree (d : ℕ) : (filler d).natDegree ≤ 930*d := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ k ∈ widths, 2*k*d := by
      refine sum_le_sum fun k _ ↦ (natDegree_prod_le _ _).trans ?_
      refine (sum_le_sum fun j _ ↦ pair_degree _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      exact le_of_eq (by ring)
    _ = _ := by rw [← sum_mul, ← mul_sum, widths_sum]; ring

theorem numerator_degree (d e : ℕ) :
    (numerator d e).natDegree ≤ 1650*d + 6*e + 1 := by
  have hz : (∏ j ∈ range (120*d+e), pair (96*d) (2*(j:ℚ)+1)).natDegree ≤
      (120*d+e)*2 := by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ ↦ pair_degree _ _).trans ?_)
    rw [sum_const, card_range, smul_eq_mul]
  unfold numerator
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le (filler_degree d)).trans ?_)
  rw [natDegree_X_add_C, natDegree_pow]
  omega

theorem expansion_exists {q d e : ℕ} (hq : 0 < q) (he : e ≤ 1) :
    ∃ c : Pole (96*d) → Fin (31*q) → ℚ, Expands (numerator d e ^ q) c := by
  apply exists_partial_fraction_numerators _ (polePoint_injective _)
  apply lt_of_le_of_lt degree_le_natDegree
  rw [natDegree_pow]
  have h : (numerator d e).natDegree < (96*d+1)*31 := by
    have := numerator_degree d e
    omega
  exact_mod_cast (show q * (numerator d e).natDegree < (96*d+1)*(31*q) from by
    rw [← mul_assoc, mul_comm _ q]
    exact Nat.mul_lt_mul_of_pos_left h hq)

theorem numerator_symm (d e q : ℕ) :
    (numerator d e ^ q).comp (C (-2*((96*d : ℕ):ℚ)) - X) =
      C ((-1 : ℚ)^(31*q)) * numerator d e ^ q := by
  let n := 96*d
  let g := (C (-2*(n:ℚ)) - X).compRingHom
  have hp (z : ℚ) : g (pair (96*d) z) = pair (96*d) z := pair_symm n z
  have hl : g (X + C ((96*d:ℕ) : ℚ)) = -(X + C ((96*d:ℕ) : ℚ)) := by
    change (X + C (n : ℚ)).comp _ = _
    rw [add_comp, X_comp, C_comp, map_mul, map_neg, map_ofNat]
    ring
  have hh : g (numerator d e) = -numerator d e := by
    simp only [numerator, filler, map_mul, map_prod, map_pow, hp, hl, neg_mul]
  change g _ = _
  rw [map_pow, hh, pow_mul, (show Odd 31 by decide).neg_one_pow, map_pow, map_neg, map_one,
    ← mul_pow, neg_one_mul]

end
end FifteenBeta
