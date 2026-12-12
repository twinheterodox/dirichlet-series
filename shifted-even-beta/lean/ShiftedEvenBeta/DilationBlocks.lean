module

public import ShiftedEvenBeta.CoefficientIntegrality
public import BetaCommon.DilationSeries

@[expose] public section

namespace ShiftedEvenBeta

open PowerSeries Finset BetaCommon

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem localNorm_two (hp : 2 < p) : localNorm p 2 = 1 := by
  exact_mod_cast localNorm_small (show 0 < 2 by decide) hp

def classSeries (n d v j : ℕ) : PowerSeries ℚ :=
  X + C (2 * (j : ℚ) + (v : ℚ)/d - 4*n)

/-- Restricting the primes to 1 modulo 2d fixes each class individually. -/
private theorem dilation_class_chunk (i : ℕ) {d v : ℕ}
    (hd : 0 < d) (hdp : 2*d < p) (hv : v < 2*d) (hmod : p ≡ 1 [MOD 2*d]) :
    UnitMultiple p (∏ j ∈ range p, rescale (p : ℚ) (classSeries p d v (i*p+j)))
      (C (p : ℚ) * classSeries 1 d v i) := by
  obtain ⟨m, hm, he⟩ := dilation_class_shift (by omega : 0 < 2*d) hv.le hmod
  push_cast at he
  have hu : 2*(m:ℚ)+(v:ℚ)/d = (p:ℚ)*((v:ℚ)/d) := by
    field_simp at he ⊢
    linarith
  let f (j : ℕ) := rescale (p : ℚ) (classSeries p d v (i*p+j))
  have hf (j : ℕ) : f j = C (2*((j : ℚ) - m) + (p : ℚ)*(2*(i : ℚ) + (v : ℚ)/d - 4)) +
      C (p : ℚ)*X := by
    simp only [f, classSeries, map_add, rescale_X, rescale_constant]
    rw [add_comm, ← map_add]
    congr 1
    apply congrArg (C (R := ℚ))
    push_cast
    linear_combination (norm := ring) hu
  have hsel : f m = C (p : ℚ) * classSeries 1 d v i := by
    rw [hf]
    simp only [sub_self, mul_zero, zero_add, map_mul, classSeries, Nat.cast_one, mul_one, mul_add]
    rw [add_comm]
  refine ⟨∏ j ∈ (range p).erase m, f j, UnitReduction.prod _ ?_, ?_⟩
  · intro j hj
    obtain ⟨hne, hlt⟩ := mem_erase.mp hj
    rw [hf]
    refine UnitReduction.linear (localNorm_unit_add ?_ (localNorm_mul_lt localNorm_self ?_))
      localNorm_self
    · rw [localNorm_mul, localNorm_two (by omega), localNorm_diff_unit hm (mem_range.mp hlt) hne, one_mul]
    rw [sub_eq_add_neg]
    refine (localNorm_add _ _).trans (max_le ((localNorm_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact_mod_cast localNorm_nat (p := p) (2*i)
    · rw [localNorm_div, localNorm_small hd (by omega), div_one]
      exact localNorm_nat _
    · exact_mod_cast localNorm_int (p := p) (-4)
  · rw [← hsel]
    exact (mul_prod_erase _ f (mem_range.mpr hm)).symm

theorem dilation_gridBlock {d v : ℕ} (hd : 0 < d) (hdp : 2*d < p)
    (hv : v < 2*d) (hmod : p ≡ 1 [MOD 2*d]) :
    UnitMultiple p (rescale (p : ℚ) (atPoint 0 (gridBlock p d v)))
      (C ((p : ℚ)^5) * atPoint 0 (gridBlock 1 d v)) := by
  have h := UnitMultiple.prod (range 5) (fun i _ ↦ dilation_class_chunk i hd hdp hv hmod)
  rw [gridBlock, map_prod, map_prod, split_dilation_product, gridBlock, map_prod]
  rw [prod_mul_distrib, prod_const, card_range] at h
  simpa only [atPoint_add, zero_add, Nat.mul_one, classSeries, map_pow] using h

private theorem gridFactor_unit {d : ℕ} (hd : 0 < d) (hdp : 2*d < p) :
    localNorm p (gridFactor d) = 1 := by
  have hp : p.Prime := Fact.out
  apply localNorm_nat_unit
  rw [← ZMod.natCast_eq_zero_iff, gridFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  apply mul_ne_zero
  · apply pow_ne_zero
    exact fun bad ↦ (by omega : 2*d ≠ 0)
      (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad) hdp)
  · apply prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hq₁, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [Nat.cast_pow]
    apply pow_ne_zero
    exact fun bad ↦ hq₁.ne_zero (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad)
      ((Nat.le_of_dvd hd hqd).trans_lt (by omega)))

theorem dilation_blockFactor {d : ℕ} (hd : 0 < d) (hdp : 2*d < p) :
    UnitMultiple p (C (blockFactor p d) * C ((p : ℚ)^5)) (C (blockFactor 1 d)) := by
  let a := (gridFactor d : ℚ)
  have hu : localNorm p a = 1 := gridFactor_unit hd hdp
  have hn : a ≠ 0 := by intro he; simp [he] at hu
  refine ⟨C ((a^p / ((p.factorial : ℚ) / p)^5) / a), UnitReduction.constant ?_, ?_⟩
  · rw [localNorm_div, localNorm_div, localNorm_pow, localNorm_pow,
      localNorm_factorial_unit, hu, one_pow, one_pow, div_one, div_one]
  · rw [← map_mul, ← map_mul]
    congr 1
    simp only [blockFactor, Nat.factorial_one, Nat.cast_one, one_pow, pow_one, div_one]
    change a^p / (p.factorial : ℚ)^5 * (p : ℚ)^5 = a * _
    rw [mul_div_cancel₀ _ hn, div_pow, div_div_eq_mul_div]
    ring

theorem dilation_scaled_block {d a : ℕ} (hd : 0 < d) (hdp : 2*d < p)
    (ha : a < 2*d) (hmod : p ≡ 1 [MOD 2*d]) :
    UnitMultiple p
      (rescale (p : ℚ) (atPoint 0 (Polynomial.C (blockFactor p d) * gridBlock p d a)))
      (atPoint 0 (Polynomial.C (blockFactor 1 d) * gridBlock 1 d a)) := by
  obtain ⟨V, hv, he⟩ := dilation_gridBlock hd hdp ha hmod
  obtain ⟨U, hu, he'⟩ := dilation_blockFactor hd hdp
  refine ⟨U*V, hu.mul hv, ?_⟩
  rw [map_mul, map_mul, map_mul, atPoint_C, atPoint_C, rescale_constant,
    he, ← mul_assoc, ← mul_assoc, he']
  ring

def modulus (B : ℕ) := 4 * (2*B-1).factorial

theorem dilation_scaledNumerator {B : ℕ} (hpB : 2*(2*B-1) < p)
    (hmod : p ≡ 1 [MOD modulus B]) :
    UnitMultiple p (rescale (p : ℚ) (atPoint 0 (scaledNumerator B p)))
      (atPoint 0 (scaledNumerator B 1)) := by
  rw [scaledNumerator_factor, scaledNumerator_factor]
  simp only [map_prod]
  refine UnitMultiple.prod _ fun d hd ↦ UnitMultiple.prod _ fun v hv ↦ ?_
  obtain ⟨hd₀, hdB⟩ := mem_denominators.mp hd
  have hdiv : 2*d ∣ modulus B := Nat.mul_dvd_mul (by decide) (Nat.dvd_factorial hd₀.pos hdB)
  exact dilation_scaled_block hd₀.pos (by omega) (mem_classes.mp hv).1 (hmod.of_dvd hdiv)

end

end ShiftedEvenBeta
