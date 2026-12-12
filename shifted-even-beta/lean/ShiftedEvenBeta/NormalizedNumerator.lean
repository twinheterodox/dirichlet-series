module

public import ShiftedEvenBeta.DenominatorFactors

@[expose] public section

namespace ShiftedEvenBeta

open Finset Polynomial BetaCommon

noncomputable def gridBlock (n d v : ℕ) : Polynomial ℚ :=
  ∏ j ∈ range (5*n), (X + C (2 * (j : ℚ) + (v : ℚ)/d - 4*n))

def blockFactor (n d : ℕ) : ℚ := (gridFactor d : ℚ)^n / (n.factorial : ℚ)^5

noncomputable def scaledNumerator (B n : ℕ) : Polynomial ℚ :=
  C ((normalizer B : ℚ)^n / (n.factorial : ℚ)^(5 * oddTotientSum B)) * numerator B n

theorem scaledNumerator_factor (B n : ℕ) :
    scaledNumerator B n =
      ∏ d ∈ denominators B, ∏ v ∈ classes d, (C (blockFactor n d) * gridBlock n d v) := by
  have hc : (normalizer B : ℚ)^n / (n.factorial : ℚ)^(5 * oddTotientSum B) =
      ∏ d ∈ denominators B, ∏ _v ∈ classes d, blockFactor n d := by
    unfold normalizer oddTotientSum
    rw [Nat.cast_prod, ← prod_pow, mul_sum, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    apply prod_congr rfl
    intro d hd
    rw [prod_const, classes_card (mem_denominators.mp hd).1, blockFactor, div_pow,
      Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm d.totient]
  unfold scaledNumerator
  rw [hc, map_prod]
  simp only [map_prod, prod_mul_distrib]
  rfl

/-- After clearing d from each factor the progression step is 2d.
The factor 2^5 accounts for the extra prime divisor of this step. -/
theorem gridFactor_bonus {d : ℕ} (hd : Odd d) :
    gridFactor d = classBonus 5 (2*d) * d^5 := by
  have hp : 2 ∉ d.primeFactors := fun h ↦ hd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  rw [gridFactor, classBonus, Nat.primeFactors_mul (by decide) hd.pos.ne',
    Nat.prime_two.primeFactors, singleton_union, prod_insert hp, mul_pow]
  rw [show (5 + (2 - 2)) / (2 - 1) = (5 : ℕ) by decide]
  ac_rfl

theorem atPoint_gridBlock {n d v : ℕ} (hd : Odd d) (i : Pole n) :
    atPoint (polePoint i) (C (blockFactor n d) * gridBlock n d v) =
      (↑(translatedBlock n 5 (2*d) d ((v:ℤ) - d * (4*(n:ℤ) + 2*(i.val:ℤ)))) : PowerSeries ℚ) := by
  let w : ℤ := (v:ℤ) - d * (4*(n:ℤ) + 2*(i.val:ℤ))
  let f (j : ℕ) := PowerSeries.X + PowerSeries.C (polePoint i + (2*(j:ℚ)+(v:ℚ)/d-4*n))
  have hd' : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  let g : Polynomial ℚ →+* PowerSeries ℚ := coeToPowerSeries.ringHom
  have hg (x : ℚ) : g (C x) = PowerSeries.C x := coe_C x
  have hterm (j : ℕ) : g (C (d:ℚ)*X+C (((2*d:ℕ):ℚ)*(j:ℚ)+(w:ℚ))) = PowerSeries.C (d:ℚ) * f j := by
    change ((C (d:ℚ)*X+C (((2*d:ℕ):ℚ)*(j:ℚ)+(w:ℚ)) : Polynomial ℚ) : PowerSeries ℚ) = _
    simp only [Polynomial.coe_add, Polynomial.coe_mul, coe_C, coe_X, f, mul_add]
    rw [← map_mul]
    congr 2
    unfold polePoint w
    push_cast
    field_simp
    ring
  have hfac : blockFactor n d = (classBonus 5 (2*d):ℚ)^n / (n.factorial:ℚ)^5 * (d:ℚ)^(5*n) := by
    rw [blockFactor, gridFactor_bonus hd, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
    ring
  change atPoint (polePoint i) (C (blockFactor n d) * gridBlock n d v) = g (translatedBlock n 5 (2*d) d w)
  unfold gridBlock translatedBlock
  rw [map_mul, atPoint_C, map_prod, map_mul, map_prod, hg]
  simp only [atPoint_add, hterm, prod_mul_distrib, prod_const, card_range, ← map_pow]
  change PowerSeries.C (blockFactor n d) * (∏ j ∈ range (5*n), f j) = _
  rw [hfac, map_mul, mul_assoc]

theorem atPoint_scaledNumerator_integral (B n : ℕ) (i : Pole n) :
    IntegralAtScale (2*(n.lcmUpto:ℚ)) (atPoint (polePoint i) (scaledNumerator B n)) := by
  rw [scaledNumerator_factor, map_prod]
  apply IntegralAtScale.prod
  intro d hd
  rw [map_prod]
  apply IntegralAtScale.prod
  intro v _
  have ho := (mem_denominators.mp hd).1
  rw [atPoint_gridBlock ho]
  have := ho.pos
  simpa only [Nat.cast_ofNat] using
    (translatedBlock_integralAtScale (n := n) (L := 5) (by omega : 0 < 2*d) d 2
      ((v:ℤ) - d * (4*(n:ℤ) + 2*(i.val:ℤ))))

end ShiftedEvenBeta
