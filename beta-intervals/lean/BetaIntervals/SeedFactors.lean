module

public import BetaIntervals.SeedCode

@[expose] public section
namespace FifteenBeta.IntervalSeed
open PoweredBeta hiding widths numerator filler
open Finset PowerSeries BetaCommon

def pairCode (i : ℕ) (z : ℤ) : Code :=
  (Code.linear (96-2*(i:ℤ) + -z)).mul (Code.linear (96-2*(i:ℤ) + z))

def outerCode (i : ℕ) := Code.prod (List.range 120) (fun j ↦ pairCode i (2*j+1))
def innerCode (i : ℕ) := Code.prod inner (fun k ↦
  Code.prod (List.range (k)) (fun j ↦ pairCode i (96-2*(j:ℤ))))
def numCode (i : ℕ) := ((Code.linear (96-2*(i:ℤ))).mul
    ((outerCode i).pow 3)).mul (innerCode i)

def denCode (i : ℕ) := Code.prod (List.range 97) (fun j ↦
  if j = i then Code.one else Code.linear (2*((j:ℤ)-i)))

theorem pair_codes (i : ℕ) (z : ℤ) :
    Codes (localMap P i (pair 96 (z:ℚ))) (pairCode i z) := by
  rw [map_pair]; exact (Codes.linear _).mul (Codes.linear _)

theorem outer_codes (i : ℕ) :
    Codes (localMap P i (∏ j ∈ range 120, pair 96 (2*(j:ℚ)+1))) (outerCode i) := by
  rw [map_prod]
  apply Codes.range
  intro j
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
    using pair_codes i (2*j+1)

theorem inner_codes (i : ℕ) : Codes (localMap P i (filler 1)) (innerCode i) := by
  rw [filler, map_prod, show widths = inner.toFinset by decide,
    List.prod_toFinset _ (show inner.Nodup by decide)]
  apply Codes.prod
  intro k
  simp only [map_prod, mul_one, Nat.cast_one]
  apply Codes.range
  intro j
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    using pair_codes i (96-2*(j:ℤ))

theorem numerator_codes (i : ℕ) :
    Codes (localMap P i (numerator 1 0)) (numCode i) := by
  have h : localMap P i (Polynomial.X + Polynomial.C ((96:ℕ):ℚ)) =
      lin P (96-2*(i:ℤ)) := by simpa using map_linear P i 96 0
  rw [numerator, map_mul, map_mul, map_pow]
  simp only [mul_one, add_zero, h]
  exact ((Codes.linear _).mul ((outer_codes i).pow 3)).mul (inner_codes i)

theorem denominator_codes (i : Pole 96) (S : ℕ) :
    Codes (localMap P i.val (otherPoleFactors polePoint S i)) ((denCode i.val).pow S) := by
  let f (j : ℕ) := if j = i.val then (1:PowerSeries ℚ) else lin P (2*((j:ℤ)-i.val))
  have hc : Codes (∏ j ∈ range 97, f j) (denCode i.val) := by
    apply Codes.range
    intro j; unfold f; split
    · exact Codes.one
    · exact Codes.linear _
  have he : ∏ j ∈ range 97, f j =
      ∏ j ∈ univ.erase i, lin P (2*((j.val:ℤ)-i.val)) := by
    rw [← Fin.prod_univ_eq_prod_range, ← mul_prod_erase _ _ (mem_univ i),
      show f i.val = 1 by simp [f], one_mul]
    exact prod_congr rfl fun j hj ↦ ite_eq_right (fun h ↦ (mem_erase.mp hj).1 (Fin.ext h))
  rw [he] at hc
  simp only [otherPoleFactors,poleFactor,map_prod,map_pow,local_pole,prod_pow]
  exact hc.pow S
end FifteenBeta.IntervalSeed
