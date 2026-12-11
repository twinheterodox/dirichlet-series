module

public import EvenBetaCounts.Gram
public import EvenBetaCounts.Multiplier
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

namespace EvenBetaCounts

open Finset Polynomial

def positiveReducedNumerators (d : ℕ) : Finset ℕ :=
  (Ico 1 (1 + 2 * d)).filter d.Coprime

/-- A common set of positive distances containing every odd grid distance. -/
noncomputable def kernelDistances (B : ℕ) : Finset ℚ :=
  (Icc 1 B).biUnion fun d ↦ (positiveReducedNumerators d).image fun v : ℕ ↦ (v : ℚ) / d

theorem kernelDistance_pos {B : ℕ} {a : ℚ} (ha : a ∈ kernelDistances B) : 0 < a := by
  obtain ⟨d, hd, v, hv, rfl⟩ := by
    simpa only [kernelDistances, mem_biUnion, mem_image] using ha
  have hd₁ := (mem_Icc.mp hd).1
  have hv₁ := (mem_Ico.mp (mem_filter.mp hv).1).1
  exact div_pos (by exact_mod_cast (show 0 < v by omega))
    (by exact_mod_cast (show 0 < d by omega))

theorem oddGridDistance_mem {B b j : ℕ} (hb : 0 < b) (hbB : b ≤ B) (hj : j < b) :
    ((2 * j + 1 : ℕ) : ℚ) / b ∈ kernelDistances B := by
  let a := ((2 * j + 1 : ℕ) : ℚ) / b
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : a ≤ 2 := by
    apply (div_le_iff₀ hbQ).mpr
    exact_mod_cast (show 2 * j + 1 ≤ 2 * b by omega)
  have hdiv : a.den ∣ b := by
    have h := Rat.den_dvd (↑(2 * j + 1 : ℕ) : ℤ) (↑b : ℤ)
    simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast, a] using h
  have hnum : 0 < a.num := Rat.num_pos.mpr ha
  have habs : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg hnum.le
  have haCast : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℚ)) habs
  have hreduced : (a.num.natAbs : ℚ) / a.den = a := by rw [haCast, Rat.num_div_den]
  have hbound : a.num.natAbs ≤ 2 * a.den := by
    have h := (div_le_iff₀ (show (0 : ℚ) < a.den by exact_mod_cast a.den_pos)).mp
      (hreduced.trans_le ha₂)
    exact_mod_cast h
  apply mem_biUnion.mpr
  refine ⟨a.den, mem_Icc.mpr ⟨a.den_pos, (Nat.le_of_dvd hb hdiv).trans hbB⟩, ?_⟩
  apply mem_image.mpr
  refine ⟨a.num.natAbs, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, by omega⟩,
    a.reduced.symm⟩, hreduced⟩
  have hpos : 0 < a.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  omega

private theorem positiveReducedNumerators_card_le (d : ℕ) :
    (positiveReducedNumerators d).card ≤ 2 * d.totient := by
  have hunion : Ico 1 (1 + d) ∪ Ico (1 + d) ((1 + d) + d) =
      Ico (1 : ℕ) (1 + 2 * d) := by
    rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
    congr 1
    omega
  unfold positiveReducedNumerators
  rw [← hunion, filter_union]
  exact (card_union_le _ _).trans (by
    rw [Nat.filter_coprime_Ico_eq_totient, Nat.filter_coprime_Ico_eq_totient, two_mul])

theorem kernelDistances_card_le (B : ℕ) : (kernelDistances B).card ≤ 2 * totientSum B := by
  unfold kernelDistances totientSum
  calc
    _ ≤ ∑ d ∈ Icc 1 B, ((positiveReducedNumerators d).image fun v : ℕ ↦ (v : ℚ) / d).card :=
      card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 B, 2 * d.totient :=
      sum_le_sum fun d _ ↦ card_image_le.trans (positiveReducedNumerators_card_le d)
    _ = _ := (mul_sum ..).symm

noncomputable def kernelFactor (a : ℚ) : Polynomial ℤ :=
  C ((a.den : ℤ)^2) * X + C (a.num^2)

noncomputable def kernelDenominator (B : ℕ) : Polynomial ℤ :=
  ∏ a ∈ kernelDistances B, kernelFactor a

def oddGridDistance (b j : ℕ) : ℚ := ((2*j+1 : ℕ) : ℚ) / b

def kernelCoefficient (b j : ℕ) : ℤ :=
  let a := oddGridDistance b j
  (-2 : ℤ) * (-1)^(b - 1 - j) * a.num * (a.den : ℤ)

noncomputable def kernelNumerator (B b : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range b,
    C (kernelCoefficient b j) *
      ∏ c ∈ (kernelDistances B).erase (oddGridDistance b j), kernelFactor c

theorem kernelFactor_eval (a : ℚ) (x : ℝ) :
    (kernelFactor a).eval₂ (Int.castRingHom ℝ) x = (a.den : ℝ)^2 * (x + (a : ℝ)^2) := by
  rw [kernelFactor, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
  change (↑((a.den : ℤ)^2) : ℝ) * x + ↑(a.num^2) = _
  push_cast
  rw [Rat.cast_def, div_pow]
  have hd : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  field_simp

private theorem kernelProduct_eval (D : Finset ℚ) (x : ℝ) :
    (∏ a ∈ D, kernelFactor a).eval₂ (Int.castRingHom ℝ) x =
      ∏ a ∈ D, (a.den : ℝ)^2 * (x + (a : ℝ)^2) := by
  change eval₂RingHom (Int.castRingHom ℝ) x (∏ a ∈ D, kernelFactor a) = _
  rw [map_prod]
  exact prod_congr rfl fun a _ ↦ kernelFactor_eval a x

private theorem kernelNumerator_eval (B b : ℕ) (x : ℝ) :
    (kernelNumerator B b).eval₂ (Int.castRingHom ℝ) x =
      ∑ j ∈ range b, (kernelCoefficient b j : ℝ) *
        ∏ c ∈ (kernelDistances B).erase (oddGridDistance b j),
          (c.den : ℝ)^2 * (x + (c : ℝ)^2) := by
  rw [kernelNumerator, eval₂_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_C, kernelProduct_eval]
  rfl

theorem kernelDenominator_pos {B : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 < (kernelDenominator B).eval₂ (Int.castRingHom ℝ) x := by
  rw [kernelDenominator, kernelProduct_eval]
  apply prod_pos
  intro a ha
  have hd : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hp : (0 : ℝ) < (a : ℝ) := by exact_mod_cast kernelDistance_pos ha
  positivity

/-- Dividing the integral kernel numerator by its common denominator
recovers the paired rational sum on the nonnegative real axis. -/
theorem kernelNumerator_div_denominator {B b : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    {x : ℝ} (hx : 0 ≤ x) :
    (kernelNumerator B b).eval₂ (Int.castRingHom ℝ) x /
      (kernelDenominator B).eval₂ (Int.castRingHom ℝ) x =
        ∑ j ∈ range b, (-2 : ℝ) * (-1)^(b - 1 - j) * (oddGridDistance b j : ℝ) /
          (x + (oddGridDistance b j : ℝ)^2) := by
  have hden := (kernelDenominator_pos (B := B) hx).ne'
  rw [kernelNumerator_eval, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  let a := oddGridDistance b j
  have ha : a ∈ kernelDistances B := oddGridDistance_mem hb hbB (mem_range.mp hj)
  let f (c : ℚ) := (c.den : ℝ)^2 * (x + (c : ℝ)^2)
  let other := ∏ c ∈ (kernelDistances B).erase a, f c
  have hprod : f a * other = (kernelDenominator B).eval₂ (Int.castRingHom ℝ) x := by
    rw [kernelDenominator, kernelProduct_eval]
    exact mul_prod_erase _ f ha
  have hother : other ≠ 0 := fun hz ↦ hden (by rw [← hprod, hz, mul_zero])
  have hd : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hp : (0 : ℝ) < (a : ℝ) := by exact_mod_cast kernelDistance_pos ha
  have hnum : (a.num : ℝ) = (a.den : ℝ) * (a : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have hquad : 0 < x + (a : ℝ)^2 := by positivity
  change (↑((-2 : ℤ) * (-1)^(b - 1 - j) * a.num * (a.den : ℤ)) : ℝ) * other /
    _ = -2 * (-1)^(b - 1 - j) * (a : ℝ) / (x + (a : ℝ)^2)
  rw [← hprod]
  push_cast
  rw [hnum]
  dsimp only [f]
  field_simp

theorem kernelNumerator_natDegree {B b : ℕ} (hb : 0 < b) (hbB : b ≤ B) :
    (kernelNumerator B b).natDegree ≤ (kernelDistances B).card - 1 := by
  unfold kernelNumerator
  apply natDegree_sum_le_of_forall_le
  intro j hj
  let a := oddGridDistance b j
  have ha : a ∈ kernelDistances B := oddGridDistance_mem hb hbB (mem_range.mp hj)
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ (kernelDistances B).erase a, 1 := by
      refine sum_le_sum fun c _ ↦ ?_
      unfold kernelFactor
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
      · rw [natDegree_C]
        decide
    _ = _ := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha]

noncomputable def kernelMultiplier (B b n : ℕ) : Polynomial ℤ :=
  homogeneousMultiplier ((kernelDistances B).card - 1)
    (fun j ↦ (kernelNumerator B b).coeff j.val) n

theorem kernelMultiplier_midpoint {B b : ℕ} (hb : 0 < b) (hbB : b ≤ B) (y : ℝ) :
    (kernelMultiplier B b 1).eval₂ (Int.castRingHom ℂ) (-2 + Complex.I * y) =
      (Complex.I * y) * (kernelNumerator B b).eval₂ (Int.castRingHom ℂ) ((y : ℂ)^2) := by
  rw [kernelMultiplier, homogeneousMultiplier_midpoint, eval₂_eq_sum_range'
    (Int.castRingHom ℂ) (Nat.lt_succ_of_le (kernelNumerator_natDegree hb hbB))]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ ((kernelNumerator B b).coeff j : ℂ) * ((y : ℂ)^2)^j) _

theorem kernelMultiplier_degree_margin {B r s : ℕ} (hB : 0 < B) (hr : 3 ≤ r)
    (hdeg : (2*r+4)*totientSum B < s+1) :
    2 * ((kernelDistances B).card - 1) + 1 + 3 ≤ s+1 := by
  have hmem : oddGridDistance 1 0 ∈ kernelDistances B :=
    oddGridDistance_mem (by decide) (by omega) (by decide)
  have hpos := card_pos.mpr ⟨_, hmem⟩
  have hcard := kernelDistances_card_le B
  have hmul := Nat.mul_le_mul_right (totientSum B) (show 10 ≤ 2*r+4 by omega)
  omega

private theorem kernelTerm_eval_zero {B b j : ℕ} {a : ℚ} (ha : a ∈ kernelDistances B)
    (hne : a ≠ oddGridDistance b j) :
    (kernelCoefficient b j : ℝ) *
      (∏ c ∈ (kernelDistances B).erase (oddGridDistance b j),
        (c.den : ℝ)^2 * (-(a : ℝ)^2 + (c : ℝ)^2)) = 0 := by
  rw [prod_eq_zero (mem_erase.mpr ⟨hne, ha⟩) (by ring), mul_zero]

private theorem oddGridDistance_min_lt {b d j : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : b < (2*j+1)*d) : oddGridDistance d 0 < oddGridDistance b j := by
  rw [show oddGridDistance d 0 = (1 : ℚ) / d by simp [oddGridDistance], oddGridDistance,
    div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb), one_mul]
  exact_mod_cast h

private theorem kernelNumerator_eval_diagonal {B b : ℕ} (hb : 0 < b) (hbB : b ≤ B) :
    (kernelNumerator B b).eval₂ (Int.castRingHom ℝ) (-(oddGridDistance b 0 : ℝ)^2) ≠ 0 := by
  let a := oddGridDistance b 0
  have ha : a ∈ kernelDistances B := oddGridDistance_mem hb hbB hb
  rw [kernelNumerator_eval, sum_eq_single_of_mem 0 (mem_range.mpr hb)]
  · refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr ?_)
    · change (↑(-2 * (-1)^(b - 1 - 0) * a.num * (a.den : ℤ)) : ℝ) ≠ 0
      push_cast
      have hn : (a.num : ℝ) ≠ 0 := by exact_mod_cast (Rat.num_pos.mpr (kernelDistance_pos ha)).ne'
      have hd : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hn) hd
    · intro c hc
      have hc' := mem_erase.mp hc
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast kernelDistance_pos hc'.2
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast kernelDistance_pos ha
      refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr c.den_ne_zero)) ?_
      intro h
      have he : (c : ℝ)^2 = (a : ℝ)^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
      · exact hc'.1 (by exact_mod_cast he)
      · linarith
  · intro j _ hj
    apply kernelTerm_eval_zero ha
    apply (oddGridDistance_min_lt hb hb ?_).ne
    have hj' : 1 < 2*j+1 := by omega
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hj' hb

/-- The first distance of each grid gives a triangular evaluation matrix. -/
theorem kernelNumerators_linearIndependent (B : ℕ) :
    LinearIndependent ℝ (fun b : Fin B ↦ (kernelNumerator B (b.val+1)).map (Int.castRingHom ℝ)) := by
  apply linearIndependent_of_triangular_eval _ (fun b ↦ -(oddGridDistance (b.val+1) 0 : ℝ)^2)
  · intro b
    rw [eval_map]
    exact kernelNumerator_eval_diagonal (Nat.succ_pos b.val) b.isLt
  · intro i j hij
    let a := oddGridDistance (j.val+1) 0
    have ha : a ∈ kernelDistances B := oddGridDistance_mem (Nat.succ_pos j.val) j.isLt
      (Nat.succ_pos j.val)
    rw [eval_map, kernelNumerator_eval]
    refine sum_eq_zero fun k _ ↦ kernelTerm_eval_zero ha ?_
    apply (oddGridDistance_min_lt (Nat.succ_pos i.val) (Nat.succ_pos j.val) ?_).ne
    exact (Nat.succ_lt_succ hij).trans_le (by
      simpa only [one_mul] using Nat.mul_le_mul_right (j.val+1) (show 1 ≤ 2*k+1 by omega))

end EvenBetaCounts
