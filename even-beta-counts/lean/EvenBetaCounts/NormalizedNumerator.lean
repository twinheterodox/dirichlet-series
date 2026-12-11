module

public import EvenBetaCounts.DenominatorFactors

@[expose] public section

namespace EvenBetaCounts

open Finset Polynomial

noncomputable def gridBlock (r n d a : ℕ) : Polynomial ℚ :=
  ∏ j ∈ range ((2*r+4)*n), (X + C ((j : ℚ) + (a : ℚ)/d - (r*n : ℕ)))

def blockFactor (L n d : ℕ) : ℚ := (classNormalizer L d : ℚ)^n / (n.factorial : ℚ)^L

noncomputable def scaledNumerator (B r n : ℕ) : Polynomial ℚ :=
  C ((normalizer B (2*r+4) : ℚ)^n / (n.factorial : ℚ)^(totientSum B*(2*r+4))) * numerator B r n

private theorem blockFactor_one (L n : ℕ) : blockFactor L n 1 = 1 / (n.factorial : ℚ)^L := by
  simp [blockFactor, classNormalizer, Nat.primeFactors_one]

theorem scaledNumerator_factor {B : ℕ} (hB : 0 < B) (r n : ℕ) :
    scaledNumerator B r n = (X + C (-(r*n : ℕ) : ℚ)) *
      (C (blockFactor (2*r+4) n 1) * gridBlock r n 1 1) *
      ∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d,
        (C (blockFactor (2*r+4) n d) * gridBlock r n d a) := by
  let L := 2*r+4
  have hs : Icc 1 B = insert 1 (Icc 2 B) := by
    ext d
    simp only [mem_insert, mem_Icc]
    omega
  have hc : (normalizer B L : ℚ)^n / (n.factorial : ℚ)^(totientSum B*L) =
      blockFactor L n 1 * ∏ d ∈ Icc 2 B, (blockFactor L n d) ^ d.totient := by
    have hnorm : normalizer B L = ∏ d ∈ Icc 2 B, classNormalizer L d ^ d.totient := by
      rw [normalizer, hs, prod_insert (by simp)]
      simp [classNormalizer, Nat.primeFactors_one]
    have htot : totientSum B = 1 + ∑ d ∈ Icc 2 B, d.totient := by
      rw [totientSum, hs, sum_insert (by simp), Nat.totient_one]
    rw [hnorm, htot, Nat.cast_prod, ← prod_pow, Nat.add_mul, one_mul, sum_mul, pow_add,
      ← prod_pow_eq_pow_sum, blockFactor_one]
    simp only [blockFactor, Nat.cast_pow, div_pow, prod_div_distrib, ← pow_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, Nat.mul_comm L]
    ac_rfl
  have hn : numerator B r n = gridBlock r n 1 1 * (X + C (-(r*n : ℕ) : ℚ)) *
      ∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, gridBlock r n d a := by
    unfold numerator
    rw [prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub, gridBlock, div_one]
  change C ((normalizer B L : ℚ)^n / (n.factorial : ℚ)^(totientSum B*L)) * numerator B r n = _
  rw [hc, hn, C_mul]
  have hp (d : ℕ) (hd : d ∈ Icc 2 B) :
      (∏ a ∈ nonintegralClasses d, C (blockFactor L n d) * gridBlock r n d a) =
        C (blockFactor L n d ^ d.totient) *
          ∏ a ∈ nonintegralClasses d, gridBlock r n d a := by
    rw [prod_mul_distrib, prod_const, nonintegralClasses_card (mem_Icc.mp hd).1, map_pow]
  change _ = _ * (C (blockFactor L n 1) * gridBlock r n 1 1) *
    ∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, (C (blockFactor L n d) * gridBlock r n d a)
  rw [prod_congr rfl hp, prod_mul_distrib, ← map_prod]
  ac_rfl

private theorem poleTaylor_gridBlock {r n d a : ℕ} (hd : 0 < d) (i : Pole n) :
    poleTaylor (polePoint i) (C (blockFactor (2*r+4) n d) * gridBlock r n d a) =
      (↑(translatedBlock n (2*r+4) d ((a:ℤ) - d * ((r:ℤ)*n + 4*(i.val:ℤ)))) : PowerSeries ℚ) := by
  let L := 2*r+4
  let v : ℤ := (a:ℤ) - d * ((r:ℤ)*n + 4*(i.val:ℤ))
  let f (j : ℕ) := PowerSeries.X + PowerSeries.C (polePoint i + ((j:ℚ)+(a:ℚ)/d-(r*n:ℕ)))
  have hd' : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let g : Polynomial ℚ →+* PowerSeries ℚ := coeToPowerSeries.ringHom
  have hg (x : ℚ) : g (C x) = PowerSeries.C x := coe_C x
  have hterm (j : ℕ) : g (C (d:ℚ)*X+C ((d:ℚ)*(j:ℚ)+(v:ℚ))) = PowerSeries.C (d:ℚ) * f j := by
    change ((C (d:ℚ)*X+C ((d:ℚ)*(j:ℚ)+(v:ℚ)) : Polynomial ℚ) : PowerSeries ℚ) = _
    simp only [Polynomial.coe_add, Polynomial.coe_mul, coe_C, coe_X, f, mul_add]
    rw [← map_mul]
    congr 2
    simp only [polePoint, v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul]
    field_simp
    ring
  have hfac : blockFactor L n d = (classBonus L d:ℚ)^n / (n.factorial:ℚ)^L * (d:ℚ)^(L*n) := by
    unfold blockFactor classNormalizer classBonus
    push_cast
    rw [mul_pow, ← pow_mul]
    ring
  change poleTaylor (polePoint i) (C (blockFactor L n d) * gridBlock r n d a) = g (translatedBlock n L d v)
  unfold gridBlock translatedBlock
  rw [map_mul, poleTaylor_C, map_prod, map_mul, map_prod, hg]
  simp only [poleTaylor_linear, hterm, prod_mul_distrib, prod_const, card_range, ← map_pow]
  change PowerSeries.C (blockFactor L n d) * (∏ j ∈ range (L*n), f j) = _
  rw [hfac, map_mul, mul_assoc]

/-- An integer change of scale preserves the integral coefficient ring. -/
theorem integralAtScale_intPolynomial (d : ℤ) (p : Polynomial ℤ) :
    IntegralAtScale (d:ℚ) (↑(p.map (Int.castRingHom ℚ)) : PowerSeries ℚ) := by
  intro n
  refine ⟨d^n * p.coeff n, ?_⟩
  rw [coeff_coe, coeff_map, Int.cast_mul, Int.cast_pow]
  rfl

private theorem integralAtScale_integer_linear (d a : ℤ) :
    IntegralAtScale (d:ℚ) (PowerSeries.X + PowerSeries.C (a:ℚ)) := by
  have h : (X + C a : Polynomial ℤ).map (Int.castRingHom ℚ) = X + C (a : ℚ) := by
    change (mapRingHom (Int.castRingHom ℚ)) (X + C a) = _
    rw [map_add]
    simp only [coe_mapRingHom, map_X, map_C]
    rfl
  have hg := integralAtScale_intPolynomial d (X + C a)
  rw [h, Polynomial.coe_add, coe_X, coe_C] at hg
  exact hg

/-- The normalized numerator has integral scaled coefficients at each pole. -/
theorem poleTaylor_scaledNumerator_integral {B : ℕ} (hB : 0 < B) (r n : ℕ) (i : Pole n) :
    IntegralAtScale (4*(n.lcmUpto:ℚ)) (poleTaylor (polePoint i) (scaledNumerator B r n)) := by
  rw [scaledNumerator_factor hB, map_mul, map_mul, map_prod]
  refine (IntegralAtScale.mul ?_ ?_).mul (IntegralAtScale.prod _ _ (fun d hd ↦ ?_))
  · rw [poleTaylor_linear]
    have h : polePoint i + (-(r*n : ℕ) : ℚ) = ((-4*(i.val:ℤ)-(r*n:ℕ):ℤ):ℚ) := by
      unfold polePoint
      push_cast
      ring
    rw [h]
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      integralAtScale_integer_linear (4*(n.lcmUpto:ℤ)) (-4*(i.val:ℤ)-(r*n:ℕ))
  · rw [poleTaylor_gridBlock (by decide : 0 < 1)]
    exact translatedBlock_integralAtScale (by decide : 0 < 1) _
  · rw [map_prod]
    apply IntegralAtScale.prod
    intro a _
    have h := (mem_Icc.mp hd).1
    rw [poleTaylor_gridBlock (by omega : 0 < d)]
    exact translatedBlock_integralAtScale (by omega : 0 < d) _

end EvenBetaCounts
