module

public import BetaCommon.IntegralSeries

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

abbrev Pole (n : ℕ) := Fin (n+1)

def polePoint {n : ℕ} (i : Pole n) : ℚ := -(i.val : ℚ)

theorem polePoint_injective (n : ℕ) : Function.Injective (polePoint (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℚ)
  dsimp [polePoint] at h
  linarith

def Expands {a n : ℕ} (P : Polynomial ℚ) (c : Pole n → Fin a → ℚ) : Prop :=
  P = ∑ i, otherPoleFactors polePoint a i * ∑ j, c i j • (X - C (polePoint i)) ^ (j : ℕ)

def poleDen (a n : ℕ) : ℚ[X] :=
  ∏ i : Pole n, (X - C (polePoint i)) ^ a

noncomputable def atPoint (t : ℚ) : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom t).toRingHom

theorem atPoint_C (t x : ℚ) : atPoint t (C x) = PowerSeries.C x := by
  change (↑(taylor t (C x)) : PowerSeries ℚ) = _
  rw [taylor_C, coe_C]

end AsymptoticBeta
