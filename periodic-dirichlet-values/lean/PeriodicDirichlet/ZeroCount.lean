module

public import PeriodicDirichlet.Variation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Polynomial Real MeasureTheory Set Filter
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ}

theorem level_moment (f : ZMod D → ℚ) (y : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    IntegrableOn (fun t ↦ t^(j-1) * levelKernel f y t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), t^(j-1) * levelKernel f y t = Gamma j * (L f j - y) := by
  have he : (fun t ↦ t^(j-1) * levelKernel f y t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t ↦ t^(j-1) * generating f t - y * laplace j 0 t) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    simp only [level_eq f y (mem_Ioi.mp ht),laplace,Nat.cast_zero,zero_add,one_mul]
    ring
  obtain ⟨hi,hv⟩ := moment f hj
  have hl := (laplace_ok hj 0).const_mul y
  refine ⟨(hi.sub hl).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hi hl,hv,integral_const_mul,laplace_int hj]
  simp
  ring

variable {y : ℝ}

theorem polynomial_integral {p : ℝ[X]}
    (h : ∀ n ∈ p.support, 2 ≤ n+1 ∧ L f (n+1) = y) :
    IntegrableOn (fun t ↦ p.eval t * levelKernel f y t) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), p.eval t * levelKernel f y t = 0 := by
  let F (i : ℕ) (t : ℝ) := p.coeff i * (t^i * levelKernel f y t)
  have he : (fun t ↦ p.eval t * levelKernel f y t) = fun t ↦ ∑ i ∈ p.support, F i t := by
    funext t
    rw [eval_eq_sum,Polynomial.sum_def,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  have hi (i) (h' : i ∈ p.support) : IntegrableOn (F i) (Ioi 0) := by
    exact (level_moment f y (h i h').1).1.const_mul _
  rw [he]
  refine ⟨integrable_finsetSum p.support hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_eq_zero fun i hi' ↦ ?_
  have hh := (level_moment f y (h i hi').1).2
  unfold F
  rw [integral_const_mul]
  simpa only [Nat.add_sub_cancel,(h i hi').2,sub_self,mul_zero] using congrArg (p.coeff i * ·) hh

theorem level_card (hf : f ≠ 0) (S : Finset ℕ)
    (h : ∀ j ∈ S, 2 ≤ j ∧ L f j = y) : S.card ≤ (levelPoly f y).natDegree := by
  by_contra! hc
  let U := S.image fun j ↦ j-1
  have hu : U.card = S.card := Finset.card_image_of_injOn (by
    intro i hi j hj he
    have := (h i hi).1
    have := (h j hj).1
    change i-1=j-1 at he
    omega)
  obtain ⟨p,c,hp,hs,hc',hpos⟩ := witness hf y U (by omega)
  obtain ⟨hi,hz⟩ := polynomial_integral (p := p) (f := f) (y := y) (by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs hn)
    rw [Nat.sub_add_cancel (show 1 ≤ j by have := (h j hj).1;omega)]
    exact h j hj)
  let μ := volume.restrict (Ioi (0:ℝ))
  have ha : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have ha' : (0 : ℝ → ℝ) ≤ᵐ[μ] (fun t ↦ c * (p.eval t * levelKernel f y t)) :=
    ha.mono fun t ht ↦ hpos t ht
  have he := (integral_eq_zero_iff_of_nonneg_ae ha' (hi.const_mul c)).mp
    (by unfold μ;rw [integral_const_mul,hz,mul_zero])
  let : NeZero (volume (Ioi (0:ℝ))) := ⟨by simp⟩
  have hr : ∀ᵐ t ∂μ, t ∉ (p.roots.toFinset : Set ℝ) :=
    ae_restrict_of_ae (p.roots.toFinset.finite_toSet.countable.ae_notMem _)
  let V := (levelPoly f y).roots.toFinset.image fun x ↦ -log x
  have hr' : ∀ᵐ t ∂μ, t ∉ (V : Set ℝ) :=
    ae_restrict_of_ae (V.finite_toSet.countable.ae_notMem _)
  obtain ⟨t,ht,het,htp,htf⟩ := (ha.and (he.and (hr.and hr'))).exists
  have hpt : p.eval t ≠ 0 := fun h0 ↦ htp (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0))
  have hft : (levelPoly f y).eval (exp (-t)) ≠ 0 := by
    intro h0
    apply htf
    exact Finset.mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr
      ((mem_roots (level_ne hf y)).mpr h0),by rw [log_exp,neg_neg]⟩
  have hd : 0 < 1-exp (-t)^D := sub_pos.mpr
    (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (NeZero.ne D))
  exact mul_ne_zero hc' (mul_ne_zero hpt
    (div_ne_zero (mul_ne_zero hft (exp_pos _).ne') hd.ne')) het

theorem few_zeros (hf : f ≠ 0) (S : Finset ℕ)
    (h : ∀ j ∈ S, 2 ≤ j ∧ L f j = 0) : S.card < D := by
  have hc := level_card hf S h
  simp only [levelPoly,map_zero,zero_mul,sub_zero] at hc
  exact hc.trans_lt (profile_degree f)

theorem few_repeats (hf : f ≠ 0) (y : ℝ) (S : Finset ℕ)
    (h : ∀ j ∈ S, 2 ≤ j ∧ L f j = y) : S.card ≤ D :=
  (level_card hf S h).trans (level_degree f y)

end PeriodicDirichlet
