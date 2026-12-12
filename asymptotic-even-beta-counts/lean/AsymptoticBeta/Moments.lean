module

public import AsymptoticBeta.Hankel
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Polynomial

def vectorPoly {m : ℕ} (u : Fin m → ℝ) : ℝ[X] :=
  ∑ j, monomial j.val (u j)

theorem vectorPoly_ne {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0) : vectorPoly u ≠ 0 := by
  intro he
  apply hu
  funext i
  have hi := congrArg (fun p : ℝ[X] ↦ p.coeff i.val) he
  simpa [vectorPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using hi

theorem vectorPoly_degree {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    (vectorPoly u).natDegree < m := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hm (show 0 < 1 by decide))
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (natDegree_monomial_le _).trans (by omega)

variable {ι : Type*}

def moment (w x : ι → ℝ) (k : ℕ) : ℝ := ∑' i, w i * x i ^ k

def Moments (w x : ι → ℝ) (D : ℕ) : Prop :=
  ∀ k < D, Summable (fun i ↦ w i * x i ^ k)

def Orthogonal (w x : ι → ℝ) (Q : ℝ[X]) (N : ℕ) : Prop :=
  ∀ P : ℝ[X], P.natDegree < N →
    HasSum (fun i ↦ w i * Q.eval (x i) * P.eval (x i)) 0

theorem moments_pairing {w x : ι → ℝ} {m N : ℕ} (h : Moments w x (N+m))
    (u : Fin m → ℝ) {k : ℕ} (hk : k < N) :
    HasSum (fun i ↦ w i * (vectorPoly u).eval (x i) * x i ^ k) (pairing (moment w x) u k) := by
  have hs (j : Fin m) (_ : j ∈ univ) :
      HasSum (fun i ↦ w i * x i ^ (k+j.val) * u j) (moment w x (k+j.val) * u j) :=
    (h _ (by omega)).hasSum.mul_right _
  refine (hasSum_sum hs).congr_fun ?_
  intro i
  rw [vectorPoly, eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial, pow_add]
  ring

theorem orthogonal_of_not_full {w x : ι → ℝ} {m N : ℕ} (hm : 0 < m)
    (h : Moments w x (N+m)) (hf : ¬ Full (moment w x) m N) :
    ∃ Q : ℝ[X], Q ≠ 0 ∧ Q.natDegree < m ∧ Orthogonal w x Q N := by
  unfold Full at hf
  push Not at hf
  obtain ⟨u, hp, hu⟩ := hf
  refine ⟨vectorPoly u,vectorPoly_ne hu,vectorPoly_degree hm u,?_⟩
  intro P hP
  have hs (k : ℕ) (hk : k ∈ range N) :
      HasSum (fun i ↦ w i * (vectorPoly u).eval (x i) * x i ^ k * P.coeff k) 0 := by
    have ht := (moments_pairing h u (mem_range.mp hk)).mul_right (P.coeff k)
    rwa [hp k (mem_range.mp hk), zero_mul] at ht
  have ht := hasSum_sum hs
  rw [sum_const_zero] at ht
  refine ht.congr_fun ?_
  intro i
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP, eval_finsetSum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  ring

end AsymptoticBeta
