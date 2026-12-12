module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Matrix

def hankel (μ : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ μ (i.val + j.val)

def pairing (μ : ℕ → ℝ) {m : ℕ} (u : Fin m → ℝ) (i : ℕ) : ℝ :=
  ∑ j, μ (i + j.val) * u j

def Full (μ : ℕ → ℝ) (m N : ℕ) : Prop :=
  ∀ u : Fin m → ℝ, (∀ i < N, pairing μ u i = 0) → u = 0

theorem full_square {μ : ℕ → ℝ} {m : ℕ} (h : Full μ m m) :
    (hankel μ m).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv (h v fun i hi ↦ congrFun hm ⟨i,hi⟩)

theorem extend_pairing {μ : ℕ → ℝ} {m N : ℕ} (v : Fin (m+1) → ℝ)
    (he : ∀ i < N, pairing μ v i = 0) (hv : v (Fin.last m) ≠ 0)
    (u : Fin m → ℝ) (hu : ∀ i < m, pairing μ u i = 0) :
    ∀ i < N, pairing μ u i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < m
    · exact hu i h
    have hsum : ∑ k : Fin (m+1), pairing μ u (i-m+k.val) * v k = 0 := by
      unfold pairing
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j _ ↦ ?_
      have ht := he (i-m+j.val) (by omega)
      calc
        _ = pairing μ v (i-m+j.val) * u j := by
          rw [pairing, sum_mul]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [show i-m+k.val+j.val = i-m+j.val+k.val by omega]
          exact mul_right_comm _ _ _
        _ = 0 := by rw [ht, zero_mul]
    rw [Fin.sum_univ_castSucc] at hsum
    have hr : ∑ k : Fin m, pairing μ u (i - m + k.castSucc.val) * v k.castSucc = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      rw [Fin.val_castSucc, ih (i - m + k.val) (by omega) (by omega), zero_mul]
    rw [hr, zero_add, Fin.val_last, Nat.sub_add_cancel (le_of_not_gt h)] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hv

theorem full_of_maximal {μ : ℕ → ℝ} {m N : ℕ} (h : Full μ m N)
    (hf : ¬ Full μ (m+1) N) : Full μ m m := by
  unfold Full at hf
  push Not at hf
  obtain ⟨v,he,hv⟩ := hf
  have hlast : v (Fin.last m) ≠ 0 := by
    intro hz
    have hr : (fun j : Fin m ↦ v j.castSucc) = 0 := by
      apply h
      intro i hi
      have ht := he i hi
      rw [pairing, Fin.sum_univ_castSucc, hz, mul_zero, add_zero] at ht
      exact ht
    apply hv
    funext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · exact hz
    · exact congrFun hr k
  exact fun u hu ↦ h u (extend_pairing v he hlast u hu)

/-- A rectangular matrix of independent initial columns contains a
nonsingular leading square of order between its width and its height. -/
theorem principal_minor {μ : ℕ → ℝ} {M N : ℕ} (hm : M ≤ N) (h : Full μ M N) :
    ∃ m ∈ Icc M N, (hankel μ m).det ≠ 0 := by
  classical
  let S := (Icc M N).filter fun i ↦ Full μ i N
  have hs : S.Nonempty := ⟨M,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hm⟩,h⟩⟩
  let m := S.max' hs
  obtain ⟨hm',hr⟩ := mem_filter.mp (max'_mem S hs)
  refine ⟨m,hm',full_square ?_⟩
  change Full μ m N at hr
  change m ∈ Icc M N at hm'
  by_cases he : m = N
  · exact he.symm ▸ hr
  apply full_of_maximal hr
  intro h'
  have hmn := mem_Icc.mp hm'
  have ht : m+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr (by omega), h'⟩
  exact (Nat.not_succ_le_self m) (le_max' S _ ht)

end AsymptoticBeta
