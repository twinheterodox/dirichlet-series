module

public import EvenBeta.PolynomialChain
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-! A formal series calculation turns local zeros of polynomial
combinations of solutions into zeros of the derivative determinant.
At a singular point the clearing polynomial can absorb the single
order lost by differentiation. -/

namespace EvenBeta

open Polynomial Function Matrix
open scoped Polynomial

variable {K : Type*} [Field K] {d : ℕ}

/-- Taylor expansion of a polynomial at `t`, regarded as a power series. -/
noncomputable def seriesAt (t : K) : K[X] →+* PowerSeries K :=
  (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (taylorAlgHom t).toRingHom

@[simp]
theorem seriesAt_apply (t : K) (p : K[X]) : seriesAt t p = (taylor t p : PowerSeries K) :=
  rfl

theorem seriesAt_derivative (t : K) (p : K[X]) :
    seriesAt t p.derivative = PowerSeries.derivative (seriesAt t p) := by
  simp [seriesAt_apply, taylor_derivative, PowerSeries.derivative_coe]

/-- Turning the Taylor expansion back into a polynomial gives the
corresponding linear-factor divisibility. -/
theorem pow_X_sub_C_dvd_of_seriesAt {t : K} {p : K[X]} {k : ℕ}
    (h : PowerSeries.X ^ k ∣ seriesAt t p) : (X - C t) ^ k ∣ p := by
  have hp : X ^ k ∣ taylor t p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    simpa using PowerSeries.X_pow_dvd_iff.mp h i hi
  obtain ⟨q, hq⟩ := hp
  refine ⟨taylor (-t) q, ?_⟩
  have he := congrArg (taylor (-t)) hq
  simpa [taylor_taylor, taylor_mul, taylor_pow, taylor_X, sub_eq_add_neg] using he

private theorem powerSeries_pow_dvd_derivative {f : PowerSeries K} {k : ℕ}
    (h : PowerSeries.X ^ k ∣ f) : PowerSeries.X ^ (k - 1) ∣ PowerSeries.derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro n hn
  rw [PowerSeries.coeff_derivative, h (n + 1) (by omega)]
  simp

theorem weighted_derivative_preserves_order {A f : PowerSeries K} {k : ℕ}
    (hA : PowerSeries.X ∣ A) (hf : PowerSeries.X ^ k ∣ f) :
    PowerSeries.X ^ k ∣ A * PowerSeries.derivative f := by
  cases k with
  | zero => simp
  | succ k =>
    have h := powerSeries_pow_dvd_derivative hf
    simpa only [Nat.add_sub_cancel, pow_succ'] using mul_dvd_mul hA h

theorem pow_dvd_iterate_weighted_derivative {A f : PowerSeries K} {k : ℕ}
    (hf : PowerSeries.X ^ k ∣ f) (j : ℕ) :
    PowerSeries.X ^ (k - j) ∣ (fun g ↦ A * PowerSeries.derivative g)^[j] f := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.sub_succ]
    exact (powerSeries_pow_dvd_derivative ih).trans (dvd_mul_left _ _)

/-- Local solutions are recorded by their formal series in the coordinate
centered at the point under consideration. -/
def LocalChainSolution (A : PowerSeries K) (b : Fin d → PowerSeries K)
    (y : Fin (d + 1) → PowerSeries K) : Prop :=
  A * PowerSeries.derivative (y 0) = 0 ∧
    ∀ i : Fin d, A * PowerSeries.derivative (y i.succ) = b i * y i.castSucc

private theorem polynomialStep_local_remainder (t : K) (A : K[X]) (b : Fin d → K[X])
    (s : Fin (d + 1) → K[X]) (y : Fin (d + 1) → PowerSeries K)
    (hy : LocalChainSolution (seriesAt t A) (fun i ↦ seriesAt t (b i)) y) :
    (∑ i, seriesAt t (polynomialStep A b s i) * y i) =
      seriesAt t A * PowerSeries.derivative (∑ i, seriesAt t (s i) * y i) := by
  have hh : (∑ i, seriesAt t (polynomialStep A b s i) * y i) =
      (∑ i, seriesAt t A * PowerSeries.derivative (seriesAt t (s i)) * y i) +
      ∑ i : Fin d, seriesAt t (b i) * seriesAt t (s i.succ) * y i.castSucc := by
    rw [Fin.sum_univ_castSucc (f := fun i ↦ seriesAt t (polynomialStep A b s i) * y i),
      Fin.sum_univ_castSucc (f := fun i ↦
        seriesAt t A * PowerSeries.derivative (seriesAt t (s i)) * y i)]
    simp only [polynomialStep_castSucc, polynomialStep_last, map_mul, map_add,
      seriesAt_derivative, add_mul, Finset.sum_add_distrib]
    abel
  rw [hh, map_sum, Finset.mul_sum]
  simp only [Derivation.leibniz, smul_eq_mul, mul_add]
  have hh' (i : Fin (d + 1)) :
      seriesAt t A * (seriesAt t (s i) * PowerSeries.derivative (y i)) +
          seriesAt t A * (y i * PowerSeries.derivative (seriesAt t (s i))) =
        seriesAt t A * PowerSeries.derivative (seriesAt t (s i)) * y i +
          seriesAt t (s i) * (seriesAt t A * PowerSeries.derivative (y i)) := by ring
  simp_rw [hh', Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [hy.1, hy.2, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem iterate_polynomialStep_local_remainder (t : K) (A : K[X]) (b : Fin d → K[X])
    (s : Fin (d + 1) → K[X]) (y : Fin (d + 1) → PowerSeries K)
    (hy : LocalChainSolution (seriesAt t A) (fun i ↦ seriesAt t (b i)) y) (k : ℕ) :
    (∑ i, seriesAt t (((polynomialStep A b)^[k] s) i) * y i) =
      (fun g ↦ seriesAt t A * PowerSeries.derivative g)^[k] (∑ i, seriesAt t (s i) * y i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      polynomialStep_local_remainder t A b _ y hy, ih]

/-- Column operations over local power series preserve the order of a
determinant when the matrix of those operations has unit determinant. -/
theorem pow_X_sub_C_dvd_det_of_local_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K[X]) (t : K) (Y : Matrix ι ι (PowerSeries K))
    (hY : IsUnit Y.det) (e : ι → ℕ)
    (h : ∀ i j, PowerSeries.X ^ e j ∣ ((RingHom.mapMatrix (seriesAt t) A) * Y) i j) :
    (X - C t) ^ (∑ j, e j) ∣ A.det := by
  apply pow_X_sub_C_dvd_of_seriesAt
  have hd := pow_dvd_det_of_column_dvd
    ((RingHom.mapMatrix (seriesAt t) A) * Y) PowerSeries.X e h
  rw [Matrix.det_mul, ← RingHom.map_det] at hd
  obtain ⟨u, hu⟩ := hY
  rw [← hu] at hd
  have hp := hd.trans (dvd_mul_right _ (↑u⁻¹ : PowerSeries K))
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hp

theorem pow_X_sub_C_dvd_det_of_chain_remainders
    (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X]) (t : K)
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (PowerSeries K)) (hY : IsUnit Y.det)
    (e : Fin (d + 1) → ℕ)
    (hcol : ∀ j, e j ≠ 0 → LocalChainSolution (seriesAt t A)
      (fun i ↦ seriesAt t (b i)) (Y.col j))
    (hR : ∀ j, PowerSeries.X ^ e j ∣ ∑ i, seriesAt t (s i) * Y i j) :
    (X - C t) ^ (∑ j, (e j - d)) ∣ (polynomialChainRows A b s).det := by
  apply pow_X_sub_C_dvd_det_of_local_columns _ _ Y hY
  intro i j
  by_cases hj : e j = 0
  · simp [hj]
  have he := iterate_polynomialStep_local_remainder t A b s (Y.col j) (hcol j hj) i.val
  change (∑ k, seriesAt t (((polynomialStep A b)^[i.val] s) k) * Y k j) = _ at he
  rw [Matrix.mul_apply]
  change PowerSeries.X ^ (e j - d) ∣
    ∑ k, seriesAt t (((polynomialStep A b)^[i.val] s) k) * Y k j
  rw [he]
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left (Nat.le_of_lt_succ i.isLt) (e j))).trans
    (pow_dvd_iterate_weighted_derivative (hR j) i.val)

theorem pow_X_sub_C_dvd_det_of_chain_remainders_at_root
    (A : K[X]) (b : Fin d → K[X]) (s : Fin (d + 1) → K[X]) (t : K) (ht : A.IsRoot t)
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (PowerSeries K)) (hY : IsUnit Y.det)
    (e : Fin (d + 1) → ℕ)
    (hcol : ∀ j, e j ≠ 0 → LocalChainSolution (seriesAt t A)
      (fun i ↦ seriesAt t (b i)) (Y.col j))
    (hR : ∀ j, PowerSeries.X ^ e j ∣ ∑ i, seriesAt t (s i) * Y i j) :
    (X - C t) ^ (∑ j, e j) ∣ (polynomialChainRows A b s).det := by
  have ht' : PowerSeries.X ∣ seriesAt t A := by
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ht
    refine ⟨seriesAt t q, ?_⟩
    rw [hq, map_mul, map_sub, seriesAt_apply, taylor_X, seriesAt_apply, taylor_C,
      Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X, add_sub_cancel_right]
  have hiter (j : Fin (d + 1)) (k : ℕ) :
      PowerSeries.X ^ e j ∣ (fun g ↦ seriesAt t A * PowerSeries.derivative g)^[k]
        (∑ i, seriesAt t (s i) * Y i j) := by
    induction k with
    | zero => exact hR j
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact weighted_derivative_preserves_order ht' ih
  apply pow_X_sub_C_dvd_det_of_local_columns _ _ Y hY
  intro i j
  by_cases hj : e j = 0
  · simp [hj]
  have he := iterate_polynomialStep_local_remainder t A b s (Y.col j) (hcol j hj) i.val
  change (∑ k, seriesAt t (((polynomialStep A b)^[i.val] s) k) * Y k j) = _ at he
  rw [Matrix.mul_apply]
  change PowerSeries.X ^ e j ∣
    ∑ k, seriesAt t (((polynomialStep A b)^[i.val] s) k) * Y k j
  rw [he]
  exact hiter j i.val

/-- A polynomial cannot have more zeros, counted with multiplicity at
distinct points, than its degree. -/
theorem sum_root_orders_le_natDegree {ι : Type*} [Fintype ι]
    (points : ι → K) (hinj : Function.Injective points) (e : ι → ℕ)
    {p : K[X]} (hp : p ≠ 0) (h : ∀ i, (X - C (points i)) ^ e i ∣ p) :
    (∑ i, e i) ≤ p.natDegree := by
  have hdvd : (∏ i, (X - C (points i)) ^ e i) ∣ p := by
    apply Fintype.prod_dvd_of_coprime _ h
    intro i j hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne (hinj.ne hij)).isUnit).pow
  have hn := natDegree_le_of_dvd hdvd hp
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C (points i)).pow (e i))] at hn
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hn

end EvenBeta
