module

public import EvenBeta.CyclicRows
public import EvenBeta.RationalDerivative
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! Clearing the denominators of a first-order triangular system keeps
its derivative rows polynomial. The determinant test can then compare
vanishing at finite points to the column degrees. -/

namespace EvenBeta

open Polynomial Function
open scoped Polynomial

variable {K : Type*} [Field K] {d : ℕ}

/-- Polynomial row operator with multiplier `A` clearing the denominators
of the links `b i / A`. -/
noncomputable def polynomialStep (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X]) :
    Fin (d + 1) → K[X] :=
  Fin.snoc (fun i ↦ A * (s i.castSucc).derivative + b i * s i.succ)
    (A * (s (Fin.last d)).derivative)

@[simp]
theorem polynomialStep_castSucc (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X])
    (i : Fin d) :
    polynomialStep A b s i.castSucc = A * (s i.castSucc).derivative + b i * s i.succ := by
  simp [polynomialStep]

@[simp]
theorem polynomialStep_last (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X]) :
    polynomialStep A b s (Fin.last d) = A * (s (Fin.last d)).derivative := by
  simp [polynomialStep]

/-- The square matrix of the first derivatives of the polynomial row,
including the original row. -/
noncomputable def polynomialChainRows (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X]) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K[X] :=
  fun i j ↦ ((polynomialStep A b)^[i.val] s) j

local notation "P" => algebraMap K[X] (RatFunc K)

private theorem iterate_algebraMap_polynomialStep (A : K[X]) (b : Fin d → K[X])
    (s : Fin (d + 1) → K[X]) (k : ℕ) (j : Fin (d + 1)) :
    P (((polynomialStep A b)^[k] s) j) =
      ((chainStep (P A • rationalDerivative K) (fun i ↦ P (b i)))^[k] (P ∘ s)) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [polynomialStep_last, map_mul, chainStep_last, smul_apply, smul_eq_mul, ← ih,
        rationalDerivative_polynomial]
    · rw [polynomialStep_castSucc, map_add, map_mul, map_mul, chainStep_castSucc,
        smul_apply, smul_eq_mul, ← ih, ← ih, rationalDerivative_polynomial]

/-- A simple pole of each link ensures the polynomial determinant is
nonzero. The links can have their simple poles at different points. -/
theorem det_polynomialChainRows_ne_zero [CharZero K] (A : K[X]) (b : Fin d → K[X])
    (hA : A ≠ 0) (hb : ∀ i, ∃ t, A.rootMultiplicity t = 1 ∧ (b i).eval t ≠ 0)
    (s : Fin (d + 1) → K[X]) (hs : s (Fin.last d) ≠ 0) :
    (polynomialChainRows A b s).det ≠ 0 := by
  have hA' := RatFunc.algebraMap_ne_zero hA
  have hno (i : Fin d) (x : RatFunc K) :
      (P A • rationalDerivative K) x + P (b i) ≠ 0 := by
    obtain ⟨t, ht, hi⟩ := hb i
    have h := rationalDerivative_add_fraction_ne_zero x ht hi
    rw [smul_apply, smul_eq_mul, show P A * rationalDerivative K x + P (b i) =
      P A * (rationalDerivative K x + P (b i) / P A) by
        rw [mul_add, mul_comm (P A) (P (b i) / P A), div_mul_cancel₀ _ hA']]
    exact mul_ne_zero hA' h
  have hd := det_chainRows_ne_zero (P A • rationalDerivative K) (fun i ↦ P (b i)) hno
    (P ∘ s) (RatFunc.algebraMap_ne_zero hs)
  have hm : (polynomialChainRows A b s).map P =
      (fun i j : Fin (d + 1) ↦
        ((chainStep (P A • rationalDerivative K) (fun i ↦ P (b i)))^[i.val] (P ∘ s)) j) := by
    ext i j
    exact iterate_algebraMap_polynomialStep A b s i.val j
  rw [← hm] at hd
  change ((RingHom.mapMatrix P) (polynomialChainRows A b s)).det ≠ 0 at hd
  rw [← RingHom.map_det] at hd
  exact fun he ↦ hd (by simp [he])

private theorem natDegree_weighted_derivative_le {A : K[X]} (hA : A.natDegree ≤ 3)
    (p : K[X]) : (A * p.derivative).natDegree ≤ p.natDegree + 2 := by
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h, derivative_C, mul_zero]
    simp
  · exact natDegree_mul_le.trans (by have := natDegree_derivative_le p; omega)

theorem natDegree_iterate_polynomialStep_le
    {A : K[X]} {b : Fin d → K[X]} (hA : A.natDegree ≤ 3) (hb : ∀ i, (b i).natDegree ≤ 2)
    {s : Fin (d + 1) → K[X]} {cap : Fin (d + 1) → ℕ} (hc : Antitone cap)
    (hs : ∀ j, (s j).natDegree ≤ cap j) (k : ℕ) (j : Fin (d + 1)) :
    (((polynomialStep A b)^[k] s) j).natDegree ≤ cap j + 2 * k := by
  induction k generalizing j with
  | zero => simpa using hs j
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [polynomialStep_last]
      have h := natDegree_weighted_derivative_le hA (((polynomialStep A b)^[k] s) (Fin.last d))
      have := ih (Fin.last d)
      omega
    · rw [polynomialStep_castSucc]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · have h := natDegree_weighted_derivative_le hA (((polynomialStep A b)^[k] s) i.castSucc)
        have := ih i.castSucc
        omega
      · have h₁ := natDegree_mul_le (p := b i) (q := ((polynomialStep A b)^[k] s) i.succ)
        have h₂ := hb i
        have h₃ := ih i.succ
        have h₄ := hc (show i.castSucc ≤ i.succ from Nat.le_succ _)
        omega

/-- A degree bound for a determinant from individual column bounds. -/
theorem natDegree_det_le_of_column_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι K[X]) (cap : ι → ℕ) (h : ∀ i j, (Q i j).natDegree ≤ cap j) :
    Q.det.natDegree ≤ ∑ j, cap j := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h (σ i) i)

private theorem pow_dvd_weighted_derivative {A p : K[X]} {t : K} {e : ℕ}
    (hA : X - C t ∣ A) (hp : (X - C t)^e ∣ p) :
    (X - C t)^e ∣ A * p.derivative := by
  cases e with
  | zero => simp
  | succ e =>
    have h := pow_sub_one_dvd_derivative_of_pow_dvd hp
    simpa only [Nat.add_sub_cancel, pow_succ'] using mul_dvd_mul hA h

theorem pow_dvd_iterate_polynomialStep {A : K[X]} {b : Fin d → K[X]} {t : K}
    (hA : X - C t ∣ A) {s : Fin (d + 1) → K[X]} {e : Fin (d + 1) → ℕ}
    (he : Monotone e) (hs : ∀ j, (X - C t) ^ e j ∣ s j) (k : ℕ) (j : Fin (d + 1)) :
    (X - C t) ^ e j ∣ ((polynomialStep A b)^[k] s) j := by
  induction k generalizing j with
  | zero => exact hs j
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [polynomialStep_last]
      exact pow_dvd_weighted_derivative hA (ih _)
    · rw [polynomialStep_castSucc]
      apply dvd_add (pow_dvd_weighted_derivative hA (ih _))
      have hle := he (show i.castSucc ≤ i.succ from Nat.le_succ _)
      exact ((pow_dvd_pow _ hle).trans (ih i.succ)).trans (dvd_mul_left _ _)

/-- Divisibility of a determinant from divisibility in each column. -/
theorem pow_dvd_det_of_column_dvd {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Q : Matrix ι ι R) (p : R) (e : ι → ℕ) (h : ∀ i j, p ^ e j ∣ Q i j) :
    p ^ (∑ j, e j) ∣ Q.det := by
  rw [Matrix.det_apply', ← Finset.prod_pow_eq_pow_sum]
  apply Finset.dvd_sum
  intro σ _
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ h (σ j) j).trans (dvd_mul_left _ _)

end EvenBeta
