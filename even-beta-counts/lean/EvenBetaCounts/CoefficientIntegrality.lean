module

public import EvenBetaCounts.NormalizedNumerator

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

def normalizationAtPole {n : ℕ} (S : ℕ) (i : Pole n) : ℤ :=
  ((-1 : ℤ) ^ i.val * (((n+1)*n.choose i.val : ℕ) : ℤ)) ^ S

private theorem normalizationAtPole_eq {n : ℕ} (S : ℕ) (i : Pole n) :
    (normalizationAtPole S i : ℚ) *
        (4^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S =
      4^(S*n) * ((n+1).factorial : ℚ)^S := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hchoose : (n.choose i.val : ℚ) * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) =
      n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  let a : ℚ := (-1) ^ i.val
  have ha : a*a = 1 := by
    dsimp only [a]
    rw [← pow_add]
    exact (show Even (i.val+i.val) from ⟨i.val,rfl⟩).neg_one_pow
  have hh : (a * (↑(n+1 : ℕ) * (n.choose i.val : ℚ))) *
      (4^n * a * (i.val.factorial:ℚ) * ((n-i.val).factorial:ℚ)) =
        4^n * ((n+1).factorial:ℚ) := by
    calc
      _ = 4^n * (↑(n+1 : ℕ) : ℚ) * ((n.choose i.val:ℚ) * (i.val.factorial:ℚ) *
          ((n-i.val).factorial:ℚ)) * (a*a) := by ring
      _ = _ := by rw [ha,mul_one,hchoose,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
  unfold normalizationAtPole
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul]
  rw [← mul_pow, Nat.mul_comm S n, pow_mul, ← mul_pow]
  exact congrArg (fun x : ℚ ↦ x ^ S) hh

private theorem poleTaylor_mapped_int_integral {n : ℕ} (i : Pole n) (P : Polynomial ℤ) :
    IntegralAtScale (4*(Nat.lcmUpto n:ℚ))
      (poleTaylor (polePoint i) (P.map (Int.castRingHom ℚ))) := by
  let w : ℤ := -4 * i.val
  have hw : (w : ℚ) = polePoint i := by
    simp only [w,polePoint,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  rw [poleTaylor_apply, ← hw, taylor_apply]
  have he : (X + C (w:ℚ) : Polynomial ℚ) = (X + C w : Polynomial ℤ).map (Int.castRingHom ℚ) := by
    change _ = (mapRingHom (Int.castRingHom ℚ)) (X + C w)
    rw [map_add]
    simp only [coe_mapRingHom,map_X,map_C]
    rfl
  rw [he, ← map_comp]
  have h := integralAtScale_intPolynomial (4*(Nat.lcmUpto n:ℤ)) (P.comp (X + C w))
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using h

theorem poleExpansion_local_series {B r S n : ℕ} (hB : 0 < B) (W : Polynomial ℤ)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n (W.map (Int.castRingHom ℚ)) c)
    (i : Pole n) :
    ∃ A : PowerSeries ℚ, IntegralAtScale (4*(Nat.lcmUpto n:ℚ)) A ∧
      A * normalizedPoleDen i S = poleTaylor (polePoint i) (W.map (Int.castRingHom ℚ)) *
        poleTaylor (polePoint i) (scaledNumerator B r n) ∧
      ∀ j : Fin S, (normalizationAtPole S i : ℚ) * PowerSeries.coeff j.val A = c i j := by
  let x := polePoint i
  let Y := weightedNumerator B r S n (W.map (Int.castRingHom ℚ))
  let Q := poleTaylor x (otherPoleFactors polePoint S i)
  let V := normalizedPoleDen i S
  let d : ℚ := (4^n * (-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S
  let a : ℤ := normalizationAtPole S i
  let N := poleTaylor x (W.map (Int.castRingHom ℚ)) * poleTaylor x (scaledNumerator B r n)
  let T := PowerSeries.C (a:ℚ) * N * V.invOfUnit 1
  have hQ : Q = PowerSeries.C d * V := poleTaylor_otherFactors i
  have hV : PowerSeries.constantCoeff V = 1 := normalizedPoleDen_constant i S
  have hN : IntegralAtScale (4*(Nat.lcmUpto n:ℚ)) N :=
    (poleTaylor_mapped_int_integral i W).mul (poleTaylor_scaledNumerator_integral hB r n i)
  have hy : poleTaylor x Y = PowerSeries.C ((a:ℚ)*d) * N := by
    rw [normalizationAtPole_eq S i]
    unfold Y weightedNumerator N scaledNumerator normalization
    simp only [map_mul,poleTaylor_C]
    rw [← PowerSeries.C.map_mul]
    have hh : (4:ℚ)^(S*n) * ((n+1).factorial:ℚ)^S *
        ((normalizer B (2*r+4):ℚ)^n / (n.factorial:ℚ)^(totientSum B*(2*r+4))) =
        (4:ℚ)^(S*n)*(normalizer B (2*r+4):ℚ)^n*((n+1).factorial:ℚ)^S /
          (n.factorial:ℚ)^(totientSum B*(2*r+4)) := by ring
    calc
      _ = (PowerSeries.C ((4:ℚ)^(S*n) * ((n+1).factorial:ℚ)^S) *
          PowerSeries.C ((normalizer B (2*r+4):ℚ)^n / (n.factorial:ℚ)^(totientSum B*(2*r+4)))) *
          (poleTaylor x (W.map (Int.castRingHom ℚ)) * poleTaylor x (numerator B r n)) := by
            rw [← map_mul, hh]
            ac_rfl
      _ = _ := by ac_rfl
  obtain ⟨u,hu,hc'⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  change PowerSeries.constantCoeff Q = (u:ℚ) at hu
  have hQunit : IsUnit Q := PowerSeries.isUnit_iff_constantCoeff.mpr (hu.symm ▸ u.isUnit)
  have hTV : T * Q = poleTaylor x Y := by
    rw [hy,hQ]
    unfold T
    have hh := PowerSeries.invOfUnit_mul V 1 (show PowerSeries.constantCoeff V = ((1:ℚˣ):ℚ) from hV)
    calc
      _ = (PowerSeries.C (a:ℚ) * PowerSeries.C d) * N * (V.invOfUnit 1 * V) := by ac_rfl
      _ = _ := by rw [hh,mul_one,← map_mul]
  have he : T = poleTaylor x Y * Q.invOfUnit u := by
    apply hQunit.mul_right_injective
    change Q * T = Q * (poleTaylor x Y * Q.invOfUnit u)
    rw [mul_comm Q T,hTV,mul_left_comm Q,PowerSeries.mul_invOfUnit Q u hu,mul_one]
  refine ⟨N * V.invOfUnit 1, hN.mul ((normalizedPoleDen_integral i S).invOfUnit_one hV), ?_, ?_⟩
  · change N * V.invOfUnit 1 * V = N
    rw [mul_assoc, PowerSeries.invOfUnit_mul V 1 (show PowerSeries.constantCoeff V = ((1:ℚˣ):ℚ) from hV), mul_one]
  · intro j
    have hcc := hc' j
    change PowerSeries.coeff j.val (poleTaylor x Y * Q.invOfUnit u) = c i j at hcc
    rw [← he, show T = PowerSeries.C (a:ℚ) * (N * V.invOfUnit 1) by unfold T; rw [mul_assoc],
      PowerSeries.coeff_C_mul] at hcc
    exact hcc

/-- The factorial quotient left by the other poles is an integral binomial factor. -/
theorem poleExpansion_coeff_integral {B r S n : ℕ} (hB : 0 < B) (W : Polynomial ℤ)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n (W.map (Int.castRingHom ℚ)) c)
    (i : Pole n) (j : Fin S) :
    ∃ z : ℤ, (z : ℚ) = (4*(Nat.lcmUpto n:ℚ))^j.val * c i j := by
  obtain ⟨A, hA, _, he⟩ := poleExpansion_local_series hB W hc i
  obtain ⟨z, hz⟩ := hA j.val
  refine ⟨normalizationAtPole S i * z, ?_⟩
  rw [Int.cast_mul, hz, ← he]
  ring

end EvenBetaCounts
