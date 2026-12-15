module

public import PeriodicDirichlet.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace PeriodicDirichlet

open Polynomial Finset Real
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ} {t : ℝ}

def profile (f : ZMod D → ℚ) : ℝ[X] :=
  ∑ i ∈ range D, monomial i (f (i+1) : ℝ)

omit [NeZero D] in
theorem profile_coeff (f : ZMod D → ℚ) (i : ℕ) :
    (profile f).coeff i = if i < D then (f (i+1) : ℝ) else 0 := by
  simp [profile,coeff_monomial,Finsupp.single_apply]

theorem profile_ne (hf : f ≠ 0) : profile f ≠ 0 := by
  intro h
  apply hf
  funext r
  have he := profile_coeff f (r-1).val
  rw [h,coeff_zero,ite_eq_left (r-1).val_lt,ZMod.natCast_zmod_val,sub_add_cancel] at he
  simpa using he.symm

theorem profile_degree (f : ZMod D → ℚ) : (profile f).natDegree < D := by
  by_cases hn : profile f = 0
  · simpa [hn] using NeZero.pos D
  by_contra! h
  have he := profile_coeff f (profile f).natDegree
  rw [ite_eq_right (not_lt.mpr h)] at he
  exact leadingCoeff_ne_zero.mpr hn he

def generating (f : ZMod D → ℚ) (t : ℝ) :=
  (profile f).eval (exp (-t)) * exp (-t) / (1 - exp (-t)^D)

theorem coeff_bound (f : ZMod D → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |(f r:ℝ)| ≤ C := by
  exact ⟨∑ r, |(f r:ℝ)|,sum_nonneg fun _ _ ↦ abs_nonneg _,fun r ↦
    single_le_sum (f := fun r ↦ |(f r:ℝ)|) (fun _ _ ↦ abs_nonneg _) (mem_univ r)⟩

theorem gen_sum (f : ZMod D → ℚ) (ht : 0 < t) :
    ∑' n : ℕ, (f (n+1) : ℝ) * exp (-(((n:ℝ)+1)*t)) = generating f t := by
  let x := exp (-t)
  have hp : 0 < x := exp_pos _
  have hl : x < 1 := exp_lt_one_iff.mpr (by linarith)
  let a (i : ℕ) := (f (i+1) : ℝ) * x^i
  obtain ⟨C,_,hb⟩ := coeff_bound f
  have hs : Summable a := ((summable_geometric_of_lt_one hp.le hl).mul_left C).of_norm_bounded
    fun i ↦ by simp only [a,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hp _)];gcongr;exact hb _
  have he := hs.sum_add_tsum_nat_add D
  have hshift (i : ℕ) : a (i + D) = a i * x^D := by
    simp [a,pow_add,mul_assoc]
  simp_rw [hshift,tsum_mul_right] at he
  have hf : (profile f).eval x = ∑ i ∈ range D, a i := by
    simp [profile,eval_finsetSum,eval_monomial,a]
  have hs' : (∑' i, a i) * (1-x^D) = (profile f).eval x := by rw [hf];linarith
  have ha (n : ℕ) : (f (n+1) : ℝ) * exp (-(((n:ℝ)+1)*t)) = a n * x := by
    rw [show -(((n:ℝ)+1)*t) = n*(-t)+ -t by ring,exp_add,exp_nat_mul]
    exact (mul_assoc _ _ _).symm
  simp_rw [ha]
  rw [tsum_mul_right,generating,eq_div_iff (sub_ne_zero.mpr
    (pow_lt_one₀ hp.le hl (NeZero.ne D)).ne')]
  change _ * (1-x^D) = (profile f).eval x * x
  rw [mul_right_comm,hs']

end PeriodicDirichlet
