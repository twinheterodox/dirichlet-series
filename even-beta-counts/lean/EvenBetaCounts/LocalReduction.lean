module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace EvenBetaCounts

/-- A power series with unit constant coefficient can be inverted before
or after applying a coefficient ring homomorphism. -/
theorem map_invOfUnit {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (a : PowerSeries R) (u : Rˣ)
    (hu : PowerSeries.constantCoeff a = ↑u) :
    PowerSeries.map f (a.invOfUnit u) =
      (PowerSeries.map f a).invOfUnit (Units.map f.toMonoidHom u) := by
  let A := PowerSeries.map f a
  let U := Units.map f.toMonoidHom u
  have hc : PowerSeries.constantCoeff A = ↑U := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu]
    rfl
  have hl : A * PowerSeries.map f (a.invOfUnit u) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit a u hu, map_one]
  calc
    PowerSeries.map f (a.invOfUnit u) =
        A.invOfUnit U * A * PowerSeries.map f (a.invOfUnit u) := by
          rw [PowerSeries.invOfUnit_mul A U hc, one_mul]
    _ = A.invOfUnit U := by rw [mul_assoc, hl, mul_one]

/-- Local coefficients of the quotient are computed in the coefficient
ring where the constant term of the denominator is a unit. -/
theorem map_local_coeff {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (a b : PowerSeries R) (u : Rˣ)
    (hu : PowerSeries.constantCoeff b = ↑u) (n : ℕ) :
    f (PowerSeries.coeff n (a * b.invOfUnit u)) = PowerSeries.coeff n
      (PowerSeries.map f a * (PowerSeries.map f b).invOfUnit (Units.map f.toMonoidHom u)) := by
  rw [← PowerSeries.coeff_map, map_mul, map_invOfUnit f b u hu]

/-- In the dilation calculation, this applies with the residue map on the
p-adic integers. It does not require inverting any nonunit. -/
theorem reduce_local_coeff {p : ℕ} [Fact p.Prime]
    (a b : PowerSeries ℤ_[p]) (u : ℤ_[p]ˣ)
    (hu : PowerSeries.constantCoeff b = ↑u) (n : ℕ) :
    PadicInt.toZMod (PowerSeries.coeff n (a * b.invOfUnit u)) = PowerSeries.coeff n
      (PowerSeries.map PadicInt.toZMod a *
        (PowerSeries.map PadicInt.toZMod b).invOfUnit (Units.map PadicInt.toZMod.toMonoidHom u)) :=
  map_local_coeff PadicInt.toZMod a b u hu n

end EvenBetaCounts
