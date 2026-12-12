module

public import AsymptoticBeta.Gram
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Matrix
variable {m : ℕ}

def rescale (M : Matrix (Fin m) (Fin m) ℝ) (z : ℝ) (E : ℕ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ z * M i j / (E i.val * E j.val)

theorem rescale_det (M : Matrix (Fin m) (Fin m) ℝ) (z : ℝ) (E : ℕ → ℝ) :
    (rescale M z E).det = z^m * M.det / (∏ i : Fin m, E i.val)^2 := by
  let D : Matrix (Fin m) (Fin m) ℝ := diagonal fun i ↦ (E i.val)⁻¹
  have h : rescale M z E = z • (D * M * D) := by
    ext i j
    simp only [rescale,of_apply,Matrix.smul_apply,smul_eq_mul,D,mul_diagonal,diagonal_mul,
      div_eq_mul_inv,mul_inv]
    ring
  rw [h, det_smul,Fintype.card_fin,det_mul,det_mul,show D.det =
    (∏ i : Fin m, E i.val)⁻¹ by unfold D; rw [det_diagonal,prod_inv_distrib]]
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem det_bound (M : Matrix (Fin m) (Fin m) ℝ) (g : Fin m → ℝ)
    (hg : ∀ i, 0 ≤ g i) (e : ℕ) {U : ℝ}
    (h : ∀ i j, |M i j| * (g i)^e ≤ U) :
    |M.det| * (∏ i, g i)^e ≤ (m.factorial:ℝ) * U^m := by
  rw [det_apply']
  calc
    _ ≤ (∑ σ : Equiv.Perm (Fin m), |(↑(Equiv.Perm.sign σ) : ℤ) *
        ∏ i, M (σ i) i|) * (∏ i, g i)^e :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..)
        (pow_nonneg (prod_nonneg fun i _ ↦ hg i) _)
    _ = ∑ σ : Equiv.Perm (Fin m), ∏ i, (|M (σ i) i| * (g (σ i))^e) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [abs_mul,← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one,one_mul,abs_prod,
        prod_mul_distrib,prod_pow,Equiv.prod_comp σ g]
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ _i : Fin m, U := by
      apply sum_le_sum
      intro σ _
      apply prod_le_prod₀ _ (fun i _ ↦ h (σ i) i)
      exact fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (hg _) _)
    _ = _ := by simp [Fintype.card_perm]

end AsymptoticBeta
