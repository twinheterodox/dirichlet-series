module

public import EvenBeta.LocalMultiplicity
public import Mathlib.RingTheory.PowerSeries.Log

@[expose] public section

/-! A formal Taylor coordinate for the change of variable `z = w²`. -/

namespace EvenBeta

open scoped Polynomial
open PowerSeries

variable {K : Type*} [Field K]

/-- The original (w) as a series centered at (t). -/
noncomputable def localW (t : K) : PowerSeries K := X + C t

@[simp] theorem constantCoeff_localW (t : K) : constantCoeff (localW t) = t := by
  simp [localW]

@[simp] theorem derivative_localW (t : K) : derivative (localW t) = 1 := by
  simp [localW]

@[simp] theorem seriesAt_X_eq_localW (t : K) : seriesAt t Polynomial.X = localW t := by
  simp [seriesAt_apply, Polynomial.taylor_X, localW]

@[simp] theorem seriesAt_C (t c : K) : seriesAt t (Polynomial.C c) = C c := by
  simp [seriesAt_apply]

theorem hasSubst_squareShift {t z : K} (ht : t ^ 2 = z) :
    HasSubst (localW t ^ 2 - C z) :=
  HasSubst.of_constantCoeff_zero' (by simp [ht])

/-- Substitute the centered quadratic coordinate in a Taylor series. -/
noncomputable def substituteSquare (t z : K) (ht : t ^ 2 = z) :
    PowerSeries K →ₐ[K] PowerSeries K :=
  substAlgHom (hasSubst_squareShift ht)

@[simp] theorem substituteSquare_X (t z : K) (ht : t ^ 2 = z) :
    substituteSquare t z ht X = localW t ^ 2 - C z :=
  substAlgHom_X _

@[simp] theorem substituteSquare_C (t z : K) (ht : t ^ 2 = z) (c : K) :
    substituteSquare t z ht (C c) = C c := by
  unfold substituteSquare
  rw [coe_substAlgHom, subst_C]
  rfl

@[simp] theorem constantCoeff_substituteSquare (t z : K) (ht : t ^ 2 = z) (f : PowerSeries K) :
    constantCoeff (substituteSquare t z ht f) = constantCoeff f := by
  unfold substituteSquare
  rw [coe_substAlgHom]
  exact constantCoeff_subst_of_constantCoeff_zero
    (a := localW t ^ 2 - C z) (by simp [← constantCoeff_eq, ht]) f

theorem derivative_substituteSquare (t z : K) (ht : t ^ 2 = z) (f : PowerSeries K) :
    derivative (substituteSquare t z ht f) =
      substituteSquare t z ht (derivative f) * (2 * localW t) := by
  unfold substituteSquare
  simp only [coe_substAlgHom, derivative_subst (hasSubst_squareShift ht), map_sub,
    derivative_pow, derivative_localW, derivative_C, sub_zero, Nat.reduceSubDiff,
    pow_one, Nat.cast_ofNat, mul_one]

theorem pow_X_dvd_substituteSquare {t z : K} (ht : t ^ 2 = z) {f : PowerSeries K} {m : ℕ}
    (hf : X ^ m ∣ f) : X ^ m ∣ substituteSquare t z ht f := by
  have hX : X ∣ substituteSquare t z ht X := X_dvd_iff.mpr (by simp [ht])
  obtain ⟨g, rfl⟩ := hf
  rw [map_mul, map_pow]
  exact (pow_dvd_pow_of_dvd hX m).trans (dvd_mul_right _ _)

theorem substituteSquare_seriesAt (t z : K) (ht : t ^ 2 = z) (p : K[X]) :
    substituteSquare t z ht (seriesAt z p) = seriesAt t (p.comp (Polynomial.X ^ 2)) := by
  let F : K[X] →+* PowerSeries K := (substituteSquare t z ht).toRingHom.comp (seriesAt z)
  let G : K[X] →+* PowerSeries K :=
    (seriesAt t).comp (Polynomial.compRingHom (Polynomial.X ^ 2))
  have he : F = G := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [F, G]
    · change substituteSquare t z ht (seriesAt z Polynomial.X) =
          seriesAt t (Polynomial.X.comp (Polynomial.X ^ 2))
      rw [seriesAt_X_eq_localW, Polynomial.X_comp, map_pow, seriesAt_X_eq_localW,
        localW, map_add, substituteSquare_X, substituteSquare_C, sub_add_cancel]
  exact RingHom.congr_fun he p

end EvenBeta
