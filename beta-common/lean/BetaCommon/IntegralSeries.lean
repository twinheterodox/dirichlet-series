module

public import BetaCommon.BlockCoefficients

@[expose] public section

namespace BetaCommon

open Polynomial Finset

/-- Integral coefficients after the change of variable `X ↦ d * X`. -/
def IntegralAtScale (d : ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ n, ∃ z : ℤ, (z : ℚ) = d ^ n * PowerSeries.coeff n f

theorem integralAtScale_iff {d : ℚ} {f : PowerSeries ℚ} :
    IntegralAtScale d f ↔ ∃ g : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℚ) g = PowerSeries.rescale d f := by
  constructor
  · intro h
    classical
    choose z hz using h
    refine ⟨PowerSeries.mk z, PowerSeries.ext fun n ↦ ?_⟩
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
    exact hz n
  · rintro ⟨g, hg⟩ n
    refine ⟨PowerSeries.coeff n g, ?_⟩
    have he := congrArg (PowerSeries.coeff n) hg
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale] at he
    exact he

theorem IntegralAtScale.mul {d : ℚ} {f g : PowerSeries ℚ}
    (hf : IntegralAtScale d f) (hg : IntegralAtScale d g) : IntegralAtScale d (f * g) := by
  obtain ⟨f', hf'⟩ := integralAtScale_iff.mp hf
  obtain ⟨g', hg'⟩ := integralAtScale_iff.mp hg
  exact integralAtScale_iff.mpr ⟨f' * g', by rw [map_mul, hf', hg', map_mul]⟩

theorem IntegralAtScale.one (d : ℚ) : IntegralAtScale d 1 :=
  integralAtScale_iff.mpr ⟨1, by rw [map_one, map_one]⟩

theorem IntegralAtScale.prod {d : ℚ} {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, IntegralAtScale d (f i)) : IntegralAtScale d (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using IntegralAtScale.one d
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (mem_insert_self i s)).mul (ih (fun j hj ↦ hf j (mem_insert_of_mem hj)))

theorem IntegralAtScale.pow {d : ℚ} {f : PowerSeries ℚ} (hf : IntegralAtScale d f) (n : ℕ) :
    IntegralAtScale d (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IntegralAtScale.one d
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private theorem constantCoeff_rescale (d : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (PowerSeries.rescale d f) = PowerSeries.constantCoeff f := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul]

private theorem rescale_invOfUnit {d : ℚ} {f : PowerSeries ℚ} {u : ℚˣ}
    (hu : PowerSeries.constantCoeff f = (u : ℚ)) :
    PowerSeries.rescale d (f.invOfUnit u) = (PowerSeries.rescale d f).invOfUnit u := by
  have hh : IsUnit (PowerSeries.rescale d f) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_rescale, hu]; exact u.isUnit)
  have hmul : (PowerSeries.rescale d f) * PowerSeries.rescale d (f.invOfUnit u) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit f u hu, map_one]
  apply hh.mul_right_injective
  change PowerSeries.rescale d f * PowerSeries.rescale d (f.invOfUnit u) =
    PowerSeries.rescale d f * (PowerSeries.rescale d f).invOfUnit u
  rw [hmul, PowerSeries.mul_invOfUnit _ _ ((constantCoeff_rescale d f).trans hu)]

/-- Invert the normalized denominator directly over the integers. -/
theorem IntegralAtScale.invOfUnit_one {d : ℚ} {f : PowerSeries ℚ}
    (hf : IntegralAtScale d f) (hc : PowerSeries.constantCoeff f = 1) :
    IntegralAtScale d (f.invOfUnit 1) := by
  obtain ⟨g, hg⟩ := integralAtScale_iff.mp hf
  have hg₀ : PowerSeries.constantCoeff g = 1 := by
    have he := congrArg (PowerSeries.coeff 0) hg
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc] at he
    exact Int.cast_injective (he.trans (Int.cast_one (R := ℚ)).symm)
  apply integralAtScale_iff.mpr
  refine ⟨g.invOfUnit 1, ?_⟩
  rw [map_invOfUnit (Int.castRingHom ℚ) g 1 hg₀, map_one, hg, rescale_invOfUnit hc]

/-- A scale divisible by a pole difference clears the corresponding linear factor. -/
theorem linear_factor_integralAtScale {d : ℚ} {z : ℤ} (hz : z ≠ 0)
    (hd : ∃ k : ℤ, d = (z : ℚ) * (k : ℚ)) :
    IntegralAtScale d (1 + PowerSeries.C ((z : ℚ)⁻¹) * PowerSeries.X) := by
  obtain ⟨k, hk⟩ := hd
  intro n
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by simp⟩
  by_cases h₁ : n = 1
  · subst n
    refine ⟨k, ?_⟩
    simp only [ite_false, Nat.one_ne_zero, ite_true, zero_add, mul_one, pow_one]
    rw [hk, mul_right_comm, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hz), one_mul]
  · exact ⟨0, by simp [hn, h₁]⟩


/-- The step d and the coefficient u of the variable can differ. -/
theorem translatedBlock_integralAtScale {n L d : ℕ} (hd : 0 < d) (u e : ℕ) (v : ℤ) :
    IntegralAtScale ((e : ℚ) * (n.lcmUpto : ℚ)) (↑(translatedBlock n L d u v) : PowerSeries ℚ) := by
  intro m
  obtain ⟨z, hz⟩ := translatedBlock_coeff_integral (n := n) (L := L) hd u v m
  refine ⟨(e : ℤ) ^ m * z, ?_⟩
  rw [Polynomial.coeff_coe, mul_pow, mul_assoc, ← hz, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

theorem integralAtScale_intPolynomial (d : ℤ) (p : Polynomial ℤ) :
    IntegralAtScale (d:ℚ) (↑(p.map (Int.castRingHom ℚ)) : PowerSeries ℚ) := by
  intro n
  refine ⟨d^n * p.coeff n, ?_⟩
  rw [coeff_coe, coeff_map, Int.cast_mul, Int.cast_pow]
  rfl

end BetaCommon
