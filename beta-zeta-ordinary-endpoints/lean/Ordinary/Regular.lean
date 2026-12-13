module

public import Ordinary.Curve

@[expose] public noncomputable section
namespace Ordinary
open Complex Polynomial

theorem fractions (m : ℕ) (z : Coord) :
    ∃ (n : ℕ) (p : AlgC[X]), ∀ t, point m t z =
      aeval (path m t) p / (path m t * (1-path m t))^n := by
  obtain ⟨n,p,h⟩ := IsLocalization.Away.surj denom z
  refine ⟨n,p,fun t => ?_⟩
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (path_ne m t) (path_one_ne m t)))).mpr
  have e := congrArg (point m t) h
  rw [map_mul,map_pow,point_map,point_map] at e
  simpa [denom] using e

theorem regular_smooth (m : ℕ) (z : Coord) :
    ContDiff ℝ 1 (fun t => point m t z) := by
  obtain ⟨n,p,h⟩ := fractions m z
  simp_rw [h]
  clear h
  have hp : ContDiff ℝ 1 (fun t => aeval (path m t) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n a =>
      simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      exact contDiff_const.mul ((path_smooth m).pow n)
  simp_rw [div_eq_mul_inv]
  exact hp.mul ((((path_smooth m).mul (contDiff_const.sub (path_smooth m))).pow n).inv
    (fun t => pow_ne_zero _ (mul_ne_zero (path_ne m t) (path_one_ne m t))))

theorem regular_endpoint {m t} (ht : path m t ∈ algebraicClosure ℚ ℂ) (z : Coord) :
    point m t z ∈ algebraicClosure ℚ ℂ := by
  let E := algebraicClosure ℚ ℂ
  obtain ⟨n,p,h⟩ := fractions m z
  rw [h]
  refine E.div_mem ?_ (E.pow_mem (E.mul_mem ht (E.sub_mem E.one_mem ht)) n)
  clear h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact E.mul_mem a.property (E.pow_mem ht n)

def oneForm (a : Bool) : List (Coord × Coord) :=
  [(algebraMap AlgC[X] Coord (if a then 1-X else X) * IsLocalization.Away.invSelf denom,
    algebraMap AlgC[X] Coord X)]

theorem inv_coord (m t) :
    point m t (IsLocalization.Away.invSelf denom) = (path m t * (1-path m t))⁻¹ := by
  have h := congrArg (point m t) (IsLocalization.Away.mul_invSelf (S:=Coord) denom)
  rw [map_mul,map_one,point_map] at h
  exact eq_inv_of_mul_eq_one_right (by simpa [denom] using h)

theorem iterate_eq (m : ℕ) (w : List Bool) (t : ℝ) :
    integral (path m) w t = iterateForms (fun s => point m s) (w.map oneForm) t := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    rw [integral,List.map_cons,iterateForms]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [ih,oneForm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      map_mul,point_map,aeval_X,inv_coord,form]
    have h := path_ne m s
    have h' := path_one_ne m s
    cases a <;> simp <;> field_simp <;> simp

theorem path_period (m : ℕ) (w : List Bool) : integral (path m) w 1 ∈ periods := by
  apply IntermediateField.subset_adjoin
  refine ⟨Coord,inferInstance,inferInstance,curve_smooth,point m,curve_rank,
    fun f => (regular_smooth m f).continuous.continuousOn,?_,
    regular_endpoint (by simp),regular_endpoint (by
      rw [path_one]; exact mem_algebraicClosure_iff.mpr (isIntegral_I ℚ).isAlgebraic),
    w.map oneForm,iterate_eq m w 1⟩
  refine ⟨1,fun i => (i:ℝ),by simp,by simp,fun i hi => ?_⟩
  exact ⟨by simp,fun f => (regular_smooth m f).contDiffOn⟩

end Ordinary
