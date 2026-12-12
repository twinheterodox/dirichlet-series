module

public import ShiftedEvenBeta.NormalizedNumerator

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon

def normalizationAtPole {n : ℕ} (S : ℕ) (i : Pole n) : ℤ :=
  ((-1 : ℤ) ^ i.val * ((n.choose i.val : ℕ) : ℤ)) ^ S

private theorem normalizationAtPole_eq {n : ℕ} (S : ℕ) (i : Pole n) :
    (normalizationAtPole S i : ℚ) *
        (2^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S =
      2^(S*n) * (n.factorial : ℚ)^S := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hchoose : (n.choose i.val : ℚ) * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) =
      n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  let a : ℚ := (-1) ^ i.val
  have ha : a*a = 1 := by
    dsimp only [a]
    rw [← pow_add]
    exact (show Even (i.val+i.val) from ⟨i.val,rfl⟩).neg_one_pow
  have hh : (a * (n.choose i.val : ℚ)) *
      (2^n * a * (i.val.factorial:ℚ) * ((n-i.val).factorial:ℚ)) =
        2^n * (n.factorial:ℚ) := by
    calc
      _ = 2^n * ((n.choose i.val:ℚ) * (i.val.factorial:ℚ) *
          ((n-i.val).factorial:ℚ)) * (a*a) := by ring
      _ = _ := by rw [ha,mul_one,hchoose]
  unfold normalizationAtPole
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_pow, Nat.mul_comm S n, pow_mul, ← mul_pow]
  exact congrArg (fun x : ℚ ↦ x ^ S) hh

private theorem atPoint_mapped_int_integral {n : ℕ} (i : Pole n) (P : Polynomial ℤ) :
    IntegralAtScale (2*(Nat.lcmUpto n:ℚ))
      (atPoint (polePoint i) (P.map (Int.castRingHom ℚ))) := by
  let w : ℤ := -2 * i.val
  have hw : (w : ℚ) = polePoint i := by
    simp only [w,polePoint,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  rw [atPoint_apply, ← hw, taylor_apply]
  have he : (X + C (w:ℚ) : Polynomial ℚ) = (X + C w : Polynomial ℤ).map (Int.castRingHom ℚ) := by
    change _ = (mapRingHom (Int.castRingHom ℚ)) (X + C w)
    rw [map_add]
    simp only [coe_mapRingHom,map_X,map_C]
    rfl
  rw [he, ← map_comp]
  have h := integralAtScale_intPolynomial (2*(Nat.lcmUpto n:ℤ)) (P.comp (X + C w))
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using h

theorem poleExpansion_local_series {B m S n : ℕ} (hdeg : 5 * (m * oddTotientSum B) < S) (W : Polynomial ℤ)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B m S n (W.map (Int.castRingHom ℚ)) c)
    (i : Pole n) :
    ∃ A : PowerSeries ℚ, IntegralAtScale (2*(Nat.lcmUpto n:ℚ)) A ∧
      A * normalizedPoleDen i S = atPoint (polePoint i) (W.map (Int.castRingHom ℚ)) *
        atPoint (polePoint i) (scaledNumerator B n) ^ m ∧
      ∀ j : Fin S, (normalizationAtPole S i : ℚ) * PowerSeries.coeff j.val A = c i j := by
  let x := polePoint i
  let Y := weightedNumerator B m S n (W.map (Int.castRingHom ℚ))
  let Q := atPoint x (otherPoleFactors polePoint S i)
  let V := normalizedPoleDen i S
  let d : ℚ := (2^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S
  let a : ℤ := normalizationAtPole S i
  let N := atPoint x (W.map (Int.castRingHom ℚ)) * atPoint x (scaledNumerator B n) ^ m
  let T := PowerSeries.C (a:ℚ) * N * V.invOfUnit 1
  have hQ : Q = PowerSeries.C d * V := atPoint_otherFactors i
  have hV : PowerSeries.constantCoeff V = 1 := normalizedPoleDen_constant i S
  have hN : IntegralAtScale (2*(Nat.lcmUpto n:ℚ)) N :=
    (atPoint_mapped_int_integral i W).mul ((atPoint_scaledNumerator_integral B n i).pow m)
  have hy : atPoint x Y = PowerSeries.C ((a:ℚ)*d) * N := by
    rw [normalizationAtPole_eq S i]
    have he : normalization B m S n = (2^(S*n) * (n.factorial:ℚ)^S) *
        ((normalizer B:ℚ)^n / (n.factorial:ℚ)^(5*oddTotientSum B))^m := by
      have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
      rw [normalization, div_pow, ← pow_mul, ← pow_mul,
        show 5 * oddTotientSum B * m = 5 * (m * oddTotientSum B) by ring, Nat.mul_comm n m,
        pow_sub₀ _ hfac hdeg.le]
      ring
    unfold Y weightedNumerator N scaledNumerator
    rw [he, map_mul, map_mul, map_pow, atPoint_C, map_mul (atPoint x),
      atPoint_C, map_mul (PowerSeries.C), map_pow (PowerSeries.C), mul_pow]
    ac_rfl
  obtain ⟨u,hu,hc'⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  change PowerSeries.constantCoeff Q = (u:ℚ) at hu
  have hQunit : IsUnit Q := PowerSeries.isUnit_iff_constantCoeff.mpr (hu.symm ▸ u.isUnit)
  have hTV : T * Q = atPoint x Y := by
    rw [hy,hQ]
    unfold T
    have hh := PowerSeries.invOfUnit_mul V 1 (show PowerSeries.constantCoeff V = ((1:ℚˣ):ℚ) from hV)
    calc
      _ = (PowerSeries.C (a:ℚ) * PowerSeries.C d) * N * (V.invOfUnit 1 * V) := by ac_rfl
      _ = _ := by rw [hh,mul_one,← map_mul]
  have he : T = atPoint x Y * Q.invOfUnit u := by
    apply hQunit.mul_right_injective
    change Q * T = Q * (atPoint x Y * Q.invOfUnit u)
    rw [mul_comm Q T,hTV,mul_left_comm Q,PowerSeries.mul_invOfUnit Q u hu,mul_one]
  refine ⟨N * V.invOfUnit 1, hN.mul ((normalizedPoleDen_integral i S).invOfUnit_one hV), ?_, ?_⟩
  · change N * V.invOfUnit 1 * V = N
    rw [mul_assoc, PowerSeries.invOfUnit_mul V 1 (show PowerSeries.constantCoeff V = ((1:ℚˣ):ℚ) from hV), mul_one]
  · intro j
    have hcc := hc' j
    change PowerSeries.coeff j.val (atPoint x Y * Q.invOfUnit u) = c i j at hcc
    rw [← he, show T = PowerSeries.C (a:ℚ) * (N * V.invOfUnit 1) by unfold T; rw [mul_assoc],
      PowerSeries.coeff_C_mul] at hcc
    exact hcc

/-- The factorial quotient left by the other poles is an integral binomial factor. -/
theorem poleExpansion_coeff_integral {B m S n : ℕ} (hdeg : 5 * (m * oddTotientSum B) < S) (W : Polynomial ℤ)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B m S n (W.map (Int.castRingHom ℚ)) c)
    (i : Pole n) (j : Fin S) :
    ∃ z : ℤ, (z : ℚ) = (2*(Nat.lcmUpto n:ℚ))^j.val * c i j := by
  obtain ⟨A, hA, _, he⟩ := poleExpansion_local_series hdeg W hc i
  obtain ⟨z, hz⟩ := hA j.val
  refine ⟨normalizationAtPole S i * z, ?_⟩
  rw [Int.cast_mul, hz, ← he]
  ring

end ShiftedEvenBeta
