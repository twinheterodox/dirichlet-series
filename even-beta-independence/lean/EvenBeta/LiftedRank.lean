module

public import EvenBeta.LocalMultiplicity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! The polynomial derivative system after `z = w²`. The common
denominator has simple roots at `0`, `1` and `-1`. Its links are those
of Section 6, so the polynomial determinant is nonzero. -/

namespace EvenBeta

open Polynomial
open scoped Polynomial

noncomputable def liftedMultiplier : ℂ[X] := X * (1 - X ^ 2)

noncomputable def liftedLinks {d : ℕ} (h : ℕ) (i : Fin d) : ℂ[X] :=
  if i.val = h then C 4 * X else C (-2) * (1 - X ^ 2)

theorem liftedMultiplier_ne_zero : liftedMultiplier ≠ 0 := by
  intro h
  have he := congrArg (eval (2 : ℂ)) h
  norm_num [liftedMultiplier] at he

theorem natDegree_liftedMultiplier_le : liftedMultiplier.natDegree ≤ 3 := by
  unfold liftedMultiplier
  apply natDegree_mul_le_of_le (m := 1) (n := 2) natDegree_X_le
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) (natDegree_X_pow_le _)

theorem natDegree_liftedLinks_le {d : ℕ} (h : ℕ) (i : Fin d) :
    (liftedLinks h i).natDegree ≤ 2 := by
  unfold liftedLinks
  split
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (natDegree_X_pow_le _)

private theorem simple_root_order {p : ℂ[X]} {t : ℂ} (hp : p ≠ 0)
    (ht : p.IsRoot t) (hd : p.derivative.eval t ≠ 0) :
    p.rootMultiplicity t = 1 := by
  have h₁ := (rootMultiplicity_pos hp).2 ht
  have h₂ : ¬1 < p.rootMultiplicity t := fun h ↦
    hd ((one_lt_rootMultiplicity_iff_isRoot hp).mp h).2
  omega

theorem liftedMultiplier_root_zero : liftedMultiplier.IsRoot 0 := by
  simp [IsRoot, liftedMultiplier]

theorem liftedMultiplier_root_one : liftedMultiplier.IsRoot 1 := by
  simp [IsRoot, liftedMultiplier]

theorem liftedMultiplier_root_neg_one : liftedMultiplier.IsRoot (-1) := by
  simp [IsRoot, liftedMultiplier]

theorem liftedLinks_have_simple_pole {d : ℕ} (h : ℕ) (i : Fin d) :
    ∃ t : ℂ, liftedMultiplier.rootMultiplicity t = 1 ∧ (liftedLinks h i).eval t ≠ 0 := by
  by_cases hi : i.val = h
  · refine ⟨1, simple_root_order liftedMultiplier_ne_zero liftedMultiplier_root_one ?_, ?_⟩
    · norm_num [liftedMultiplier, derivative_mul, derivative_sub, derivative_X_pow]
    · norm_num [liftedLinks, hi]
  · refine ⟨0, simple_root_order liftedMultiplier_ne_zero liftedMultiplier_root_zero ?_, ?_⟩
    · norm_num [liftedMultiplier, derivative_mul, derivative_sub, derivative_X_pow]
    · norm_num [liftedLinks, hi]

/-- The lifted multiplicity test uses this nonzero polynomial. -/
noncomputable def liftedDeterminant {d : ℕ} (h : ℕ) (s : Fin (d + 1) → ℂ[X]) : ℂ[X] :=
  (polynomialChainRows liftedMultiplier (liftedLinks h) s).det

theorem liftedDeterminant_ne_zero {d : ℕ} (h : ℕ) (s : Fin (d + 1) → ℂ[X])
    (hs : s (Fin.last d) ≠ 0) : liftedDeterminant h s ≠ 0 :=
  det_polynomialChainRows_ne_zero liftedMultiplier _ liftedMultiplier_ne_zero
    (liftedLinks_have_simple_pole h) s hs

theorem natDegree_liftedDeterminant_le {d : ℕ} (h : ℕ) {s : Fin (d + 1) → ℂ[X]}
    {cap : Fin (d + 1) → ℕ} (hc : Antitone cap) (hs : ∀ j, (s j).natDegree ≤ cap j) :
    (liftedDeterminant h s).natDegree ≤ ∑ j, (cap j + 2 * d) := by
  apply natDegree_det_le_of_column_bound
  intro i j
  exact (natDegree_iterate_polynomialStep_le natDegree_liftedMultiplier_le
    (natDegree_liftedLinks_le h) hc hs i.val j).trans (by
      have := Nat.le_of_lt_succ i.isLt
      omega)

theorem X_pow_dvd_liftedDeterminant {d : ℕ} (h : ℕ) {s : Fin (d + 1) → ℂ[X]}
    {e : Fin (d + 1) → ℕ} (he : Monotone e) (hs : ∀ j, X ^ e j ∣ s j) :
    X ^ (∑ j, e j) ∣ liftedDeterminant h s := by
  apply pow_dvd_det_of_column_dvd
  intro i j
  have hA := dvd_iff_isRoot.mpr liftedMultiplier_root_zero
  unfold polynomialChainRows
  simpa only [map_zero, sub_zero] using pow_dvd_iterate_polynomialStep
    (b := liftedLinks h) hA he (by simpa only [map_zero, sub_zero] using hs) i.val j

end EvenBeta
