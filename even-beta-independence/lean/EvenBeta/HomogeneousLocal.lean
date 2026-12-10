module

public import EvenBeta.LiftedRank
public import EvenBeta.QuadraticLocal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! At the two points with `w² = 1`, an explicit local solution has zero
entries through the correction coordinates. The remaining entries are
divided powers of the local logarithm. -/

namespace EvenBeta

open scoped Polynomial
open PowerSeries

/-- Divided power used in the logarithmic solutions. -/
noncomputable def dividedPower (L : PowerSeries ℂ) (n : ℕ) : PowerSeries ℂ :=
  C ((n.factorial : ℂ)⁻¹) * L ^ n

@[simp] theorem dividedPower_zero (L : PowerSeries ℂ) : dividedPower L 0 = 1 := by
  simp [dividedPower]

theorem derivative_dividedPower_succ (L : PowerSeries ℂ) (n : ℕ) :
    derivative (dividedPower L (n + 1)) = dividedPower L n * derivative L := by
  unfold dividedPower
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
    derivative_pow, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : ((n + 1 : ℕ) : PowerSeries ℂ) = C ((n + 1 : ℕ) : ℂ) :=
    (map_natCast _ _).symm
  have he : (↑(n + 1) * ↑n.factorial : ℂ)⁻¹ * ↑(n + 1) = (↑n.factorial : ℂ)⁻¹ := by
    field_simp
  rw [hc]
  calc
    _ = (C ((↑(n + 1) * ↑n.factorial : ℂ)⁻¹) * C (↑(n + 1) : ℂ)) * L ^ n * derivative L := by ring
    _ = _ := by rw [← map_mul, he]

theorem constantCoeff_dividedPower {L : PowerSeries ℂ} (h : constantCoeff L = 0) (n : ℕ) :
    constantCoeff (dividedPower L n) = if n = 0 then 1 else 0 := by
  cases n <;> simp [dividedPower, h]

/-- The branch of `-log(w²)` at a point with square one. -/
noncomputable def localNegLogSquare (t : ℂ) (ht : t ^ 2 = 1) : PowerSeries ℂ :=
  substituteSquare t 1 ht (-log ℂ)

@[simp] theorem constantCoeff_localNegLogSquare (t : ℂ) (ht : t ^ 2 = 1) :
    constantCoeff (localNegLogSquare t ht) = 0 := by
  simp [localNegLogSquare]

theorem seriesAt_liftedMultiplier (t : ℂ) :
    seriesAt t liftedMultiplier = localW t * (1 - localW t ^ 2) := by
  simp [liftedMultiplier, localW]

theorem seriesAt_liftedLinks {d : ℕ} (h : ℕ) (t : ℂ) (i : Fin d) :
    seriesAt t (liftedLinks h i) =
      if i.val = h then C 4 * localW t else C (-2) * (1 - localW t ^ 2) := by
  by_cases hi : i.val = h <;> simp [liftedLinks, hi, localW]

theorem weighted_derivative_localNegLogSquare (t : ℂ) (ht : t ^ 2 = 1) :
    seriesAt t liftedMultiplier * derivative (localNegLogSquare t ht) =
      C (-2) * (1 - localW t ^ 2) := by
  have he := congrArg (substituteSquare t 1 ht) (derivative_log_mul_one_add_X (A := ℂ))
  simp only [map_mul, map_add, map_one, substituteSquare_X] at he
  rw [show 1 + (localW t ^ 2 - 1) = localW t ^ 2 from by ring] at he
  rw [localNegLogSquare, derivative_substituteSquare, map_neg, map_neg,
    seriesAt_liftedMultiplier]
  have hh : localW t * (1 - localW t ^ 2) *
      (-substituteSquare t 1 ht (derivative (log ℂ)) * (2 * localW t)) =
      C (-2) * (1 - localW t ^ 2) *
        (substituteSquare t 1 ht (derivative (log ℂ)) * localW t ^ 2) := by
    rw [map_neg, map_ofNat (C : ℂ →+* PowerSeries ℂ)]
    ring
  rw [hh, he, mul_one]

/-- The homogeneous column beginning at the first pole-order coordinate. -/
noncomputable def homogeneousColumn {d : ℕ} (h : ℕ) (t : ℂ) (ht : t ^ 2 = 1)
    (i : Fin (d + 1)) : PowerSeries ℂ :=
  if i.val ≤ h then 0 else dividedPower (localNegLogSquare t ht) (i.val - h - 1)

theorem localChainSolution_homogeneousColumn {d : ℕ} (h : ℕ) (t : ℂ) (ht : t ^ 2 = 1) :
    LocalChainSolution (seriesAt t liftedMultiplier) (fun i : Fin d ↦ seriesAt t (liftedLinks h i))
      (homogeneousColumn h t ht) := by
  constructor
  · simp [homogeneousColumn]
  · intro i
    simp only [homogeneousColumn, Fin.val_succ, Fin.val_castSucc, seriesAt_liftedLinks]
    rcases lt_trichotomy i.val h with hi | hi | hi
    · simp [show i.val + 1 ≤ h by omega, hi.le, hi.ne]
    · simp [hi]
    · have hp : i.val + 1 - h - 1 = (i.val - h - 1) + 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hp,
        derivative_dividedPower_succ]
      rw [mul_left_comm, weighted_derivative_localNegLogSquare, mul_comm]

theorem constantCoeff_homogeneousColumn {d : ℕ} {h : ℕ} (hh : h < d) (t : ℂ) (ht : t ^ 2 = 1)
    (i : Fin (d + 1)) :
    constantCoeff (homogeneousColumn h t ht i) =
      if i = (⟨h + 1, by omega⟩ : Fin (d + 1)) then 1 else 0 := by
  by_cases hi : i.val ≤ h
  · rw [homogeneousColumn, ite_eq_left hi, map_zero, ite_eq_right (by
      intro hi'
      have := congrArg Fin.val hi'
      dsimp at this
      omega)]
  · rw [homogeneousColumn, ite_eq_right hi, constantCoeff_dividedPower (by simp)]
    have he : i.val - h - 1 = 0 ↔ i = (⟨h + 1, by omega⟩ : Fin (d + 1)) := by
      rw [Fin.ext_iff]
      change i.val - h - 1 = 0 ↔ i.val = h + 1
      omega
    simp only [he]

/-- A zero of the homogeneous remainder at either square root of one
contributes its full order to the polynomial determinant. -/
theorem pow_X_sub_C_dvd_liftedDeterminant_homogeneous {d h m : ℕ} (hh : h < d)
    (s : Fin (d + 1) → ℂ[X]) (t : ℂ) (ht : t ^ 2 = 1)
    (hR : X ^ m ∣ ∑ i, seriesAt t (s i) * homogeneousColumn h t ht i) :
    (Polynomial.X - Polynomial.C t) ^ m ∣ liftedDeterminant h s := by
  classical
  let j : Fin (d + 1) := ⟨h + 1, by omega⟩
  let Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (PowerSeries ℂ) :=
    Matrix.updateCol 1 j (homogeneousColumn h t ht)
  have hY : IsUnit Y.det := by
    apply (PowerSeries.isUnit_iff_constantCoeff).mpr
    rw [RingHom.map_det]
    have hmat : (constantCoeff (R := ℂ)).mapMatrix Y = 1 := by
      ext i k
      by_cases hk : k = j
      · subst k
        simp [Y, j, constantCoeff_homogeneousColumn hh t ht, Matrix.one_apply]
      · simp [Y, hk, Matrix.one_apply, apply_ite]
    rw [hmat, Matrix.det_one]
    exact isUnit_one
  have hroot : liftedMultiplier.IsRoot t := by
    simp [Polynomial.IsRoot, liftedMultiplier, ht]
  let e (k : Fin (d + 1)) := if k = j then m else 0
  have he : (∑ k, e k) = m := by simp [e]
  rw [← he]
  apply pow_X_sub_C_dvd_det_of_chain_remainders_at_root _ _ _ _ hroot _ hY
  · intro k hk
    have hk' : k = j := by by_contra h; exact hk (ite_eq_right h)
    subst k
    have hc : Y.col j = homogeneousColumn h t ht := by
      funext i
      change Y i j = _
      simp [Y]
    rw [hc]
    exact localChainSolution_homogeneousColumn (d := d) h t ht
  · intro k
    by_cases hk : k = j
    · subst k
      simpa [e, Y] using hR
    · simp [e, hk]

end EvenBeta
