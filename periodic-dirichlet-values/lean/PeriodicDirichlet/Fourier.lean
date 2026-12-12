module

public import PeriodicDirichlet.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Complex.IsIntegral

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Complex ZMod
open scoped Real
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ} {δ j : ℕ}

def angle (r : ZMod D) := (r.val : ℝ) / D

theorem angle_range (r : ZMod D) : angle r ∈ Set.Icc (0:ℝ) 1 := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  exact ⟨div_nonneg (by positivity) hd.le, (div_le_one hd).mpr (by exact_mod_cast r.val_lt.le)⟩

theorem wave (r : ZMod D) (n : ℤ) :
    fourier n ((angle r : ℝ) : AddCircle (1:ℝ)) = stdAddChar (r * (n:ZMod D)) := by
  have he : r * (n:ZMod D) = ((r.val * n : ℤ) : ZMod D) := by push_cast;rw [natCast_zmod_val]
  rw [fourier_coe_apply,he,stdAddChar_coe,angle]
  push_cast
  congr 1
  ring

def coeff (f : ZMod D → ℚ) (r : ZMod D) : ℂ :=
  (D:ℂ)⁻¹ * dft (fun k ↦ (f k:ℂ)) r

theorem invert (f : ZMod D → ℚ) (n : ℤ) :
    ∑ r : ZMod D, coeff f r * fourier n ((angle r : ℝ) : AddCircle (1:ℝ)) = (f n : ℂ) := by
  have h := congrFun (dft.symm_apply_apply (fun k ↦ (f k:ℂ))) (n:ZMod D)
  rw [invDFT_apply] at h
  simp only [smul_eq_mul,mul_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro r _
  rw [wave,coeff]
  ring

theorem matching_term (hf : Matches f δ) (hj : j % 2 = δ) (n : ℕ) :
    ∑ r : ZMod D, coeff f r * (1 / (n:ℂ)^j *
      (fourier n ((angle r : ℝ) : AddCircle (1:ℝ)) +
       (-1:ℂ)^j * fourier (-n) ((angle r : ℝ) : AddCircle (1:ℝ)))) =
    2 * ((f n : ℂ) / (n:ℂ)^j) := by
  have h : (f (-(n:ZMod D)):ℂ) = (-1:ℂ)^j * (f n : ℂ) := by
    rw [hf,← hj]
    push_cast
    simp only [neg_one_pow_eq_ite, Nat.even_iff, Nat.mod_mod]
  simp_rw [mul_left_comm (coeff f _) (1 / (n:ℂ)^j),mul_add,
    mul_left_comm (coeff f _) ((-1:ℂ)^j)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,invert,invert]
  push_cast
  rw [h,← mul_assoc ((-1:ℂ)^j),← pow_add, (show Even (j+j) from ⟨j,rfl⟩).neg_one_pow]
  ring

theorem bernoulli_series (hf : Matches f δ) (hj : j % 2 = δ) (hj' : 2 ≤ j) :
    2 * (L f j : ℂ) = ∑ r : ZMod D, coeff f r *
      (-(2 * π * I) ^ j / (j.factorial:ℂ) * bernoulliFun j (angle r)) := by
  have h := hasSum_sum (s := univ) (fun r _ ↦
    (hasSum_one_div_nat_pow_mul_fourier hj' (angle_range (r : ZMod D))).mul_left (coeff f r))
  simp_rw [matching_term hf hj] at h
  rw [← h.tsum_eq,tsum_mul_left,L,ofReal_tsum]
  push_cast
  rfl

end PeriodicDirichlet
