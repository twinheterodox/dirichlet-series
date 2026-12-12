module

public import AsymptoticBeta.Moments
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Matrix Polynomial
variable {ι : Type} {w x : ι → ℝ} {m : ℕ}

def gram (w x : ι → ℝ) (p : ℕ → ℝ[X]) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∑' a, w a * ((p i.val).eval (x a) * (p j.val).eval (x a))

def coeffMat (p : ℕ → ℝ[X]) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (p i.val).coeff j.val

theorem coeffMat_det {p : ℕ → ℝ[X]} (hp : ∀ i, (p i).Monic)
    (hd : ∀ i, (p i).natDegree = i) (m : ℕ) : (coeffMat p m).det = 1 := by
  have h : (coeffMat p m).IsLowerTriangular := by
    intro i j hij
    exact coeff_eq_zero_of_natDegree_lt ((hd i.val).trans_lt (show i.val < j.val from hij))
  rw [det_of_isLowerTriangular _ h]
  exact prod_eq_one fun i _ ↦ by
    change (p i.val).coeff i.val = 1
    simpa only [hd] using (hp i.val).coeff_natDegree

theorem gram_term {p : ℕ → ℝ[X]} (hd : ∀ i, (p i).natDegree = i)
    (hs : Moments w x (m+m)) (i j : Fin m) :
    HasSum (fun a ↦ w a * ((p i.val).eval (x a) * (p j.val).eval (x a)))
      ((coeffMat p m * hankel (moment w x) m * (coeffMat p m)ᵀ) i j) := by
  have he (j : Fin m) : vectorPoly (coeffMat p m j) = p j.val := by
    unfold vectorPoly
    simp only [coeffMat,of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ monomial k ((p j.val).coeff k)) m]
    exact ((p j.val).as_sum_range' m ((hd _).trans_lt j.isLt)).symm
  have ht (l : Fin m) (_ : l ∈ univ) :
      HasSum (fun a ↦ w a * (p j.val).eval (x a) * x a ^ l.val * coeffMat p m i l)
        (coeffMat p m i l * (hankel (moment w x) m * (coeffMat p m)ᵀ) l j) := by
    have h := (moments_pairing hs (coeffMat p m j) l.isLt).mul_right (coeffMat p m i l)
    rw [he, mul_comm (pairing ..)] at h
    exact h
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine (hasSum_sum ht).congr_fun ?_
  intro a
  rw [← he i, vectorPoly, eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [eval_monomial]
  ring

theorem gram_det {p : ℕ → ℝ[X]} (hp : ∀ i, (p i).Monic)
    (hd : ∀ i, (p i).natDegree = i) (hs : Moments w x (m+m)) :
    (gram w x p m).det = (hankel (moment w x) m).det := by
  have he : gram w x p m = coeffMat p m * hankel (moment w x) m * (coeffMat p m)ᵀ :=
    Matrix.ext fun i j ↦ (gram_term hd hs i j).tsum_eq
  rw [he, det_mul, det_mul, det_transpose,coeffMat_det hp hd,one_mul,mul_one]

end AsymptoticBeta
