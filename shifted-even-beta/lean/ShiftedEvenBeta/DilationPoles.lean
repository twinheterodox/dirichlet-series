module

public import ShiftedEvenBeta.DilationBlocks
public import ShiftedEvenBeta.Multiplier
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

namespace ShiftedEvenBeta

open PowerSeries Finset BetaCommon

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem dilation_normalizedDen (hp : 2 < p) (S : ℕ) :
    UnitMultiple p (rescale (p : ℚ) (normalizedPoleDen (0 : Pole p) S))
      (normalizedPoleDen (0 : Pole 1) S) := by
  let s := (univ : Finset (Pole p)).erase 0
  let f (i : Pole p) := (1 + C ((2 * (i.val : ℚ))⁻¹ * p) * X)^S
  have hscale : rescale (p : ℚ) (normalizedPoleDen (0 : Pole p) S) = ∏ i ∈ s, f i := by
    simp only [normalizedPoleDen, s, map_prod, map_pow, map_add, map_mul, map_one, rescale_constant,
      rescale_X, polePoint, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, neg_mul, neg_neg,
      f, ← mul_assoc]
  have hm : Fin.last p ∈ s := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  have hlast : f (Fin.last p) = normalizedPoleDen (0 : Pole 1) S := by
    have he : (univ : Finset (Pole 1)).erase 0 = {1} := by decide
    have hh : (2 * (p : ℚ))⁻¹ * p = 2⁻¹ := by
      have hp' : 0 < p := by omega
      field_simp
    rw [normalizedPoleDen, he, prod_singleton]
    rw [show f (Fin.last p) = (1 + C (2⁻¹ : ℚ) * X)^S by
      simp only [f, Fin.val_last, hh]]
    norm_num [polePoint]
  rw [hscale, ← mul_prod_erase s f hm, hlast]
  refine ⟨_, UnitReduction.prod _ ?_, rfl⟩
  intro i hi
  obtain ⟨hne, hi'⟩ := mem_erase.mp hi
  have hi₀ : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ (mem_erase.mp hi').1 (Fin.ext h)
  have hi₁ : i.val < p := by
    have : i.val ≠ p := fun h ↦ hne (Fin.ext h)
    omega
  have he : localNorm p ((2 * (i.val : ℚ))⁻¹ * p) < 1 := by
    rw [mul_comm, ← one_div]
    apply localNorm_mul_lt localNorm_self
    rw [localNorm_div, localNorm_mul, localNorm_two hp, localNorm_small hi₀ hi₁, localNorm_one]
    norm_num
  simpa only [map_one, f] using (UnitReduction.linear localNorm_one he).pow S

theorem atPoint_int_eval (P : Polynomial ℤ) :
    atPoint 0 (P.map (Int.castRingHom ℚ)) =
      P.eval₂ (Int.castRingHom (PowerSeries ℚ)) X := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, atPoint_C, atPoint_X,
      map_zero, add_zero, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    simp

omit [Fact p.Prime] in
theorem dilation_multiplier (J : ℕ) (z : Fin (J+1) → ℤ) :
    rescale (p : ℚ) (atPoint 0 ((homogeneousMultiplier J z p).map (Int.castRingHom ℚ))) =
      C ((p : ℚ)^(2*J)) *
        atPoint 0 ((homogeneousMultiplier J z 1).map (Int.castRingHom ℚ)) := by
  rw [atPoint_int_eval, atPoint_int_eval, Polynomial.hom_eval₂, rescale_X,
    show (rescale (p : ℚ)).comp (Int.castRingHom (PowerSeries ℚ)) =
      Int.castRingHom _ from Subsingleton.elim _ _, map_pow, map_natCast]
  simpa only [one_mul] using homogeneousMultiplier_scale J z 1 p (X : PowerSeries ℚ)

theorem localNorm_at_one {B m S : ℕ} (hp : 2 < p) (hdeg : 5 * (m * oddTotientSum B) < S) (W : Polynomial ℤ)
    {c : Pole 1 → Fin S → ℚ} (hc : IsPoleExpansion B m S 1 (W.map (Int.castRingHom ℚ)) c)
    (i : Pole 1) (j : Fin S) : localNorm p (c i j) ≤ 1 := by
  obtain ⟨z, hz⟩ := poleExpansion_coeff_integral hdeg W hc i j
  have h := localNorm_int (p := p) z
  have he : Nat.lcmUpto 1 = 1 := by decide
  rw [hz, he, Nat.cast_one, mul_one, localNorm_mul, localNorm_pow, localNorm_two hp,
    one_pow, one_mul] at h
  exact h

theorem zero_series {B m S n : ℕ} (hdeg : 5 * (m * oddTotientSum B) < S) (W : Polynomial ℤ)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B m S n (W.map (Int.castRingHom ℚ)) c) :
    ∃ F : PowerSeries ℚ, (∀ j : Fin S, coeff j.val F = c 0 j) ∧
      F * normalizedPoleDen (0 : Pole n) S = atPoint 0 (W.map (Int.castRingHom ℚ)) *
        atPoint 0 (scaledNumerator B n)^m := by
  obtain ⟨A, _, he, hj⟩ := poleExpansion_local_series hdeg W hc 0
  refine ⟨A, ?_, ?_⟩
  · intro j
    rw [← hj]
    simp [normalizationAtPole]
  · rw [he]
    simp [polePoint]

def dilatedCoeff (p E j : ℕ) (x : ℚ) : ℚ := ((p : ℚ)^E)⁻¹ * ((p : ℚ)^j * x)

theorem dilation_zero {B m S J : ℕ} (hdeg : 5 * (m * oddTotientSum B) < S) (hp : 2 < p) (hpB : 2*(2*B-1) < p)
    (hmod : p ≡ 1 [MOD modulus B]) (z : Fin (J+1) → ℤ)
    {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ}
    (hc : IsPoleExpansion B m S p ((homogeneousMultiplier J z p).map (Int.castRingHom ℚ)) c)
    (hd : IsPoleExpansion B m S 1 ((homogeneousMultiplier J z 1).map (Int.castRingHom ℚ)) d) :
    ∃ u : ℚ, localNorm p u = 1 ∧ ∀ j : Fin S,
      localNorm p (dilatedCoeff p (2*J) j.val (c 0 j) - u * d 0 j) < 1 := by
  obtain ⟨F, hF, he⟩ := zero_series hdeg _ hc
  obtain ⟨G, hG, hg⟩ := zero_series hdeg _ hd
  obtain ⟨U, hu, hden⟩ := dilation_normalizedDen hp S
  obtain ⟨V, hv, hnum⟩ := dilation_scaledNumerator hpB hmod
  have hv' := hv.pow m
  let H := C (((p : ℚ)^(2*J))⁻¹) * rescale (p : ℚ) F
  have heq : H * U = G * (V^m) := by
    have hunit : IsUnit (normalizedPoleDen (0 : Pole 1) S) :=
      isUnit_iff_constantCoeff.mpr (by rw [normalizedPoleDen_constant]; exact isUnit_one)
    apply hunit.mul_left_injective
    have hh := congrArg (rescale (p : ℚ)) he
    rw [map_mul, hden, map_mul, map_pow, dilation_multiplier, hnum, mul_pow] at hh
    have hp' : (p : ℚ) ≠ 0 := by positivity
    have hi : C (((p : ℚ)^(2*J))⁻¹) * C ((p : ℚ)^(2*J)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hp'), map_one]
    change H * U * _ = G * (V^m) * _
    rw [show H * U * normalizedPoleDen (0 : Pole 1) S =
      C (((p : ℚ)^(2*J))⁻¹) * (rescale (p : ℚ) F * (normalizedPoleDen (0 : Pole 1) S * U))
      by unfold H; ring, hh]
    conv_rhs => rw [mul_right_comm, hg, ← one_mul (V^m), ← hi]
    ring
  refine ⟨coeff 0 (V^m) / coeff 0 U, ?_, fun j ↦ ?_⟩
  · rw [localNorm_div, hv'.unit, hu.unit, div_one]
  · have hG' (k : ℕ) (hk : k < S) : localNorm p (coeff k G) ≤ 1 := by
      rw [hG ⟨k, hk⟩]
      exact localNorm_at_one hp hdeg _ hd _ _
    have ht := (hu.quotient hv' heq hG' j.val j.isLt).2
    unfold H at ht
    rw [coeff_C_mul, coeff_rescale, hF, hG] at ht
    exact ht

theorem localNorm_rescaled_integral (hp : 2 < p) {A : PowerSeries ℚ}
    (hA : IntegralAtScale (2 * (Nat.lcmUpto p : ℚ)) A) (j : ℕ) :
    localNorm p ((p : ℚ)^j * coeff j A) ≤ 1 := by
  obtain ⟨z, hz⟩ := hA j
  obtain ⟨m, hm⟩ := Nat.lcmUpto_dvd_factorial p
  have he : (p : ℚ)^j * coeff j A =
      ((m : ℚ) / 2 / ((p.factorial : ℚ)/p))^j * z := by
    rw [hz, hm, Nat.cast_mul, ← mul_assoc, ← mul_pow]
    have h₁ := Nat.lcmUpto_pos p
    have h₂ : 0 < m := Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz, mul_zero] at hm
      exact (Nat.factorial_pos p).ne' hm
    have h₃ := (Fact.out : p.Prime).pos
    field_simp
  rw [he, localNorm_mul, localNorm_pow, localNorm_div, localNorm_div,
    localNorm_factorial_unit, localNorm_two hp, div_one, div_one]
  exact (mul_le_of_le_one_left (localNorm_nonneg _)
    (pow_le_one₀ (localNorm_nonneg _) (localNorm_nat _))).trans (localNorm_int z)

theorem dilation_interior {B m S E : ℕ} (hp : 2 < p) (hdeg : 5 * (m * oddTotientSum B) < S) (hE : E < S)
    (W : Polynomial ℤ) {c : Pole p → Fin S → ℚ}
    (hc : IsPoleExpansion B m S p (W.map (Int.castRingHom ℚ)) c)
    (i : Pole p) (hi : i.val ≠ 0) (hi' : i.val < p) (j : Fin S) :
    localNorm p (dilatedCoeff p E j.val (c i j)) < 1 := by
  obtain ⟨A, hA, _, he⟩ := poleExpansion_local_series hdeg W hc i
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self hi hi'
  let b : ℤ := (-1 : ℤ)^i.val * m
  have hn : (normalizationAtPole S i : ℚ) = (p : ℚ)^S * (b : ℚ)^S := by
    unfold normalizationAtPole b
    rw [hm, ← mul_pow]
    push_cast
    ring
  have heq : dilatedCoeff p E j.val (c i j) =
      (p : ℚ)^(S-E) * ((b : ℚ)^S * ((p : ℚ)^j.val * coeff j.val A)) := by
    rw [dilatedCoeff, ← he, hn, pow_sub₀ _ (by positivity : (p : ℚ) ≠ 0) hE.le]
    ring
  rw [heq]
  apply localNorm_mul_lt
  · rw [localNorm_pow]
    exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self (Nat.sub_pos_of_lt hE).ne'
  · rw [localNorm_mul, localNorm_pow]
    exact (mul_le_of_le_one_left (localNorm_nonneg _)
      (pow_le_one₀ (localNorm_nonneg _) (localNorm_int _))).trans (localNorm_rescaled_integral hp hA _)

end

end ShiftedEvenBeta
