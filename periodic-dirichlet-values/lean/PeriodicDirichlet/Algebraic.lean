module

public import PeriodicDirichlet.Fourier
public import Mathlib.Algebra.Polynomial.Basis

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Complex ZMod Polynomial
open scoped Real
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ} {δ j : ℕ}

abbrev Qbar := algebraicClosure ℚ ℂ

theorem char_mem (r : ZMod D) : stdAddChar r ∈ Qbar := by
  refine mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic
    (IsIntegral.of_pow (n := D) (NeZero.pos D) ?_))
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]
  exact isIntegral_one

theorem coeff_mem (f : ZMod D → ℚ) (r : ZMod D) : coeff f r ∈ Qbar := by
  rw [coeff,dft_apply]
  exact Qbar.mul_mem (Qbar.inv_mem (Qbar.natCast_mem _)) (Qbar.sum_mem fun i _ ↦
    Qbar.mul_mem (char_mem _) (by simp : (f i:ℂ) ∈ Qbar))

omit [NeZero D] in
theorem bernoulli_mem (j : ℕ) (r : ZMod D) :
    (bernoulliFun j (angle r) : ℂ) ∈ Qbar := by
  let x := (r.val:ℚ) / D
  have hx : angle r = algebraMap ℚ ℝ x := by unfold angle x; rw [map_div₀,map_natCast,map_natCast]
  rw [bernoulliFun,hx,eval_map_apply]
  simp

theorem proportional (hf : Matches f δ) (hj : j % 2 = δ) (hj' : 2 ≤ j) :
    ∃ a : Qbar, (L f j : ℂ) = a.val * (π:ℂ)^j := by
  let b (r : ZMod D) := coeff f r * (-(2 * I)^j / (j.factorial:ℂ) * bernoulliFun j (angle r))
  have hb (r : ZMod D) : b r ∈ Qbar := by
    have hi : I ∈ Qbar := mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
    exact Qbar.mul_mem (coeff_mem _ _) (Qbar.mul_mem (Qbar.div_mem
      (Qbar.neg_mem (Qbar.pow_mem (Qbar.mul_mem (by simp : (2:ℂ) ∈ Qbar) hi) j))
      (Qbar.natCast_mem j.factorial)) (bernoulli_mem j r))
  refine ⟨⟨(∑ r, b r)/2,Qbar.div_mem (Qbar.sum_mem fun r _ ↦ hb r)
    (by simp)⟩,?_⟩
  change _ = (∑ r, b r) / 2 * (π:ℂ)^j
  rw [div_mul_eq_mul_div,eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_comm,
    bernoulli_series hf hj hj',sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  unfold b
  simp only [mul_pow]
  ring

theorem independent_powers {F : Type} [Field F] [Algebra F ℂ] {x : ℂ}
    (h : Transcendental F x) : LinearIndependent F (fun n : ℕ ↦ x ^ n) := by
  have hi := (basisMonomials F).linearIndependent.map'
    (aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
  simpa [Function.comp_def, ← C_mul_X_pow_eq_monomial] using hi

end PeriodicDirichlet
