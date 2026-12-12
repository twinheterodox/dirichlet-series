module

public import AsymptoticBeta.Denominator
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

def normalizationAtPole {n : ℕ} (S : ℕ) (i : Pole n) : ℤ :=
  ((-1 : ℤ) ^ i.val * ((n.choose i.val : ℕ) : ℤ)) ^ S

private theorem normalizationAtPole_eq {n : ℕ} (S : ℕ) (i : Pole n) :
    (normalizationAtPole S i : ℚ) *
        ((-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S =
      (n.factorial : ℚ)^S := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hchoose : (n.choose i.val : ℚ) * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) =
      n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  let a : ℚ := (-1) ^ i.val
  have ha : a*a = 1 := by
    dsimp only [a]
    rw [← pow_add]
    exact (show Even (i.val+i.val) from ⟨i.val,rfl⟩).neg_one_pow
  have hh : (a * (n.choose i.val : ℚ)) *
      (a * (i.val.factorial:ℚ) * ((n-i.val).factorial:ℚ)) =
        (n.factorial:ℚ) := by
    calc
      _ = ((n.choose i.val:ℚ) * (i.val.factorial:ℚ) *
          ((n-i.val).factorial:ℚ)) * (a*a) := by ring
      _ = _ := by rw [ha,mul_one,hchoose]
  unfold normalizationAtPole
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_pow]
  exact congrArg (fun x : ℚ ↦ x ^ S) hh

theorem coeff_integral {S n : ℕ} (P : ℚ[X])
    {c : Pole n → Fin S → ℚ} (hc : Expands (C ((n.factorial:ℚ)^S) * P) c)
    (i : Pole n) (j : Fin S)
    (hN : IntegralAtScale (n.lcmUpto:ℚ) (atPoint (polePoint i) P)) :
    ∃ z : ℤ, (z : ℚ) = (n.lcmUpto:ℚ)^j.val * c i j := by
  let x := polePoint i
  let Y := C ((n.factorial:ℚ)^S) * P
  let Q := atPoint x (otherPoleFactors polePoint S i)
  let V := normalizedPoleDen i S
  let d : ℚ := ((-1 : ℚ)^i.val * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ))^S
  let a : ℤ := normalizationAtPole S i
  let N := atPoint x P
  let T := PowerSeries.C (a:ℚ) * N * V.invOfUnit 1
  have hQ : Q = PowerSeries.C d * V := atPoint_otherFactors i
  have hV := normalizedPoleDen_constant i S
  have hy : atPoint x Y = PowerSeries.C ((a:ℚ)*d) * N := by
    rw [show (a:ℚ)*d = (n.factorial:ℚ)^S from normalizationAtPole_eq S i]
    exact (map_mul (atPoint x) _ _).trans (by rw [atPoint_C])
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
  have hA := hN.mul ((normalizedPoleDen_integral i S).invOfUnit_one hV)
  obtain ⟨z,hz⟩ := hA j.val
  have hcc := hc' j
  change PowerSeries.coeff j.val (atPoint x Y * Q.invOfUnit u) = c i j at hcc
  rw [← he, show T = PowerSeries.C (a:ℚ) * (N * V.invOfUnit 1) by unfold T; rw [mul_assoc],
    PowerSeries.coeff_C_mul] at hcc
  refine ⟨a*z,?_⟩
  rw [Int.cast_mul,hz,←hcc]
  change (a:ℚ)*((n.lcmUpto:ℚ)^j.val * PowerSeries.coeff j.val (N * V.invOfUnit 1)) = _
  ring

end AsymptoticBeta
