module

public import AsymptoticBeta.Moments
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial
variable {ι : Type*} {x w : ι → ℝ} {Q A B : ℝ[X]} {N : ℕ}

def Cauchy (w x : ι → ℝ) (Q : ℝ[X]) (z : ℝ) : ℝ :=
  ∑' i, w i * Q.eval (x i) / (z - x i)

/-- A divided difference of a polynomial of degree at most N disappears
against an orthogonal polynomial. -/
theorem Orthogonal.divided (ho : Orthogonal w x Q N) (hN : 0 < N)
    {P : ℝ[X]} (hd : P.natDegree ≤ N) {z : ℝ} (hz : ∀ i, z ≠ x i)
    (hs : Summable fun i ↦ w i * Q.eval (x i) / (z - x i)) :
    HasSum (fun i ↦ w i * Q.eval (x i) * P.eval (x i) / (z - x i))
      (P.eval z * Cauchy w x Q z) := by
  let D := P /ₘ (X - C z)
  have hD : D.natDegree < N := by
    unfold D
    rw [
      natDegree_divByMonic P (monic_X_sub_C z), natDegree_X_sub_C]
    omega
  have ht := (hs.hasSum.mul_left (P.eval z)).sub (ho D hD)
  rw [sub_zero] at ht
  refine ht.congr_fun ?_
  intro i
  have he := congrArg (eval (x i)) (modByMonic_add_div P (X - C z))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at he
  rw [← he]
  unfold D
  field_simp [sub_ne_zero.mpr (hz i)]
  ring

/-- Recurrence on the support, including the zero weights in the central gap. -/
structure Shift (w x : ι → ℝ) (A B : ℝ[X]) where
  step : ι ≃ ι
  point : ∀ i, x (step i) = x i + 1
  mass : ∀ i, A.eval (x i) * w (step i) = B.eval (x i) * w i

/-- Orthogonality gives a homogeneous equation for the transform with
the extra factor Q. We only evaluate it off the grid. -/
theorem Shift.equation (S : Shift w x A B) (ho : Orthogonal w x Q N) (hN : 0 < N)
    (ha : A.natDegree + Q.natDegree ≤ N) (hb : B.natDegree + Q.natDegree ≤ N)
    {z : ℝ} (hz : ∀ i, z ≠ x i)
    (hs : Summable fun i ↦ w i * Q.eval (x i) / (z - x i))
    (ht : Summable fun i ↦ w i * Q.eval (x i) / (z + 1 - x i)) :
    A.eval z * Q.eval z * Cauchy w x Q (z+1) =
    B.eval z * Q.eval (z+1) * Cauchy w x Q z := by
  have hz' : ∀ i, z+1 ≠ x i := by
    intro i
    obtain ⟨j,rfl⟩ := S.step.surjective i
    rw [S.point]
    exact fun h ↦ hz j (add_right_cancel h)
  have hl := ho.divided hN (P := (A*Q).comp (X - C 1)) (by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
    exact natDegree_mul_le.trans ha) hz' ht
  have hr := ho.divided hN (P := B * Q.comp (X + C 1)) (by
    refine natDegree_mul_le.trans ?_
    rwa [natDegree_comp, natDegree_X_add_C, mul_one]) hz hs
  rw [eval_comp, eval_sub, eval_X, eval_C, add_sub_cancel_right, eval_mul] at hl
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_C] at hr
  apply HasSum.unique ((S.step.hasSum_iff).mpr hl)
  refine hr.congr_fun ?_
  intro i
  simp only [Function.comp_apply, S.point, eval_comp, eval_mul, eval_sub, eval_X,
    eval_C, add_sub_cancel_right, eval_add, add_sub_add_right_eq_sub]
  rw [show w (S.step i) * Q.eval (x i + 1) * (A.eval (x i) * Q.eval (x i)) =
         A.eval (x i) * w (S.step i) * Q.eval (x i) * Q.eval (x i + 1) by ring, S.mass]
  ring

end AsymptoticBeta
