module

public import Ordinary.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section
namespace Ordinary
open Complex Finset

@[simp] theorem lift_zero (m) : liftPath m 0 = 0 := by simp [liftPath]
@[simp] theorem lift_one (m) : liftPath m 1 = turn m := by simp [liftPath]
@[simp] theorem path_zero (m) : path m 0 = -1 := by simp [path]
@[simp] theorem path_one (m) : path m 1 = I := by
  have h : Complex.exp ((m:ℂ) * (2 * Real.pi * I)) = 1 := by
    simp
  rw [path,lift_one,show turn m = m * (2 * (Real.pi:ℂ) * I) + -(Real.pi / 2 * I) by
    unfold turn tau;ring,Complex.exp_add,h,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,
    Complex.inv_I,one_mul,neg_neg]

theorem lift_smooth (m) : ContDiff ℝ 1 (liftPath m) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  exact h.mul ((h.sub contDiff_const).add contDiff_const)

theorem path_smooth (m) : ContDiff ℝ 1 (path m) :=
  (lift_smooth m).cexp.neg

theorem path_ne (m t) : path m t ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem path_inside (m) {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) : ‖path m t‖ < 1 := by
  rw [path,norm_neg,Complex.norm_exp,Real.exp_lt_one_iff]
  simpa [liftPath,turn,tau] using mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2)

theorem on_arc (m) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖path m t‖ ≤ 1 ∧ 1-path m t ∈ slitPlane := by
  rcases ht.1.eq_or_lt with h|h
  · subst t;simp [mem_slitPlane_iff]
  rcases ht.2.eq_or_lt with g|g
  · subst t;simp [mem_slitPlane_iff]
  have hn := path_inside m ⟨h,g⟩
  exact ⟨hn.le,mem_slitPlane_iff.mpr (.inl (by
    rw [sub_re,one_re];exact sub_pos.mpr ((re_le_norm _).trans_lt hn)))⟩

theorem form_cont (m a) : ContinuousOn (form (path m) a) (Set.Icc 0 1) := by
  have hz := (path_smooth m).continuous
  unfold form
  refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ ?_)
    ((path_smooth m).continuous_deriv le_rfl).continuousOn
  · cases a <;> simp <;> fun_prop
  intro t ht
  cases a
  · exact slitPlane_ne_zero (on_arc m ht).2
  · exact path_ne m t

theorem lift_deriv (m t) : HasDerivAt (liftPath m) (form (path m) true t) t := by
  have hd := ((lift_smooth m).differentiable one_ne_zero t).hasDerivAt
  have he : deriv (path m) t = path m t * deriv (liftPath m) t := by
    rw [path,neg_mul];exact hd.cexp.neg.deriv
  simpa only [form,ite_true,he,inv_mul_cancel_left₀ (path_ne m t)] using! hd

theorem poly_along (m n) : ContinuousOn (fun t => polylog n (path m t)) (Set.Icc 0 1) := by
  cases n with
  | zero =>
    intro t ht
    have hc : ContinuousAt (fun s => 1 - path m s) t := continuousAt_const.sub (path_smooth m).continuous.continuousAt
    exact (((Complex.hasDerivAt_log (on_arc m ht).2).continuousAt.comp (f := fun s => 1 - path m s)
      hc).neg).continuousWithinAt
  | succ n =>
    exact (poly_cont n).comp (path_smooth m).continuous.continuousOn
      (fun _ ht => (on_arc m ht).1)

theorem head_deriv (m) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => polylog 0 (path m s)) (form (path m) false t) t := by
  have he := (path_smooth m).differentiable one_ne_zero t
  have hd := ((Complex.hasDerivAt_log (on_arc m ht).2).scomp t
    (he.hasDerivAt.const_sub 1)).neg
  simpa only [Function.comp_def,smul_eq_mul,neg_mul,neg_neg,mul_comm,form,
    Bool.false_eq_true,ite_false,polylog] using! hd

theorem later_deriv (m n) {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => polylog (n+1) (path m s))
      (form (path m) true t * polylog n (path m t)) t := by
  have hd := (poly_deriv (path_inside m ht) (path_ne m t) n).scomp t
    ((path_smooth m).differentiable one_ne_zero t).hasDerivAt
  convert! hd using 1
  simp only [form,ite_true,smul_eq_mul,div_eq_mul_inv]
  ring

end Ordinary
