module

public import Ordinary.Independence
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Smooth.Locus

@[expose] public noncomputable section
namespace Ordinary
open Complex Filter Polynomial KaehlerDifferential

/-- Differential forms are finite sums of terms f dg. -/
def iterateForms {A : Type} (c : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | l :: w, t => ∫ s in (0 : ℝ)..t, (l.map (fun p =>
      c s p.1 * deriv (fun u => c u p.2) s)).sum * iterateForms c w s

/-- Smooth affine curves and piecewise C¹ paths, following the curve-period
approximation theorem (see the project README). -/
def periods : IntermediateField AlgC ℂ :=
  IntermediateField.adjoin AlgC {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra AlgC A)
    (_ : Algebra.Smooth AlgC A) (c : ℝ → A →ₐ[AlgC] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄AlgC] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i+1) ∧ ∀ f,
        ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))) ∧
    (∀ f, c 0 f ∈ algebraicClosure ℚ ℂ) ∧ (∀ f, c 1 f ∈ algebraicClosure ℚ ℂ) ∧
    ∃ l, z = iterateForms (fun s => c s) l 1}

def mu (ξ : ℝ) : EReal :=
   ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)

def Approximation : Prop := ∀ ξ : ℝ, (ξ:ℂ) ∈ periods → Irrational ξ → mu ξ = ((2:ℕ):EReal)

def denom : AlgC[X] := X * (1-X)

abbrev Coord := Localization.Away denom

theorem curve_smooth : Algebra.Smooth AlgC Coord := by
  have : Algebra.Smooth AlgC AlgC[X] := ⟨inferInstance,inferInstance⟩
  exact Algebra.Smooth.comp AlgC AlgC[X] Coord

theorem path_one_ne (m t) : 1 - path m t ≠ 0 := by
  intro he
  have h := (sub_eq_zero.mp he).symm
  have hv : ‖path m t‖ = 1 := by rw [h,norm_one]
  rw [path,norm_neg,Complex.norm_exp,Real.exp_eq_one_iff] at hv
  simp [liftPath,turn,tau] at hv
  rcases hv with rfl | h'
  · norm_num at h
  have ht : t = 1 := by linarith
  subst t
  have := congrArg Complex.im h
  simp at this

theorem denom_unit (m t) :
    IsUnit ((aeval (path m t) : AlgC[X] →ₐ[AlgC] ℂ).toRingHom denom) := by
  simpa [denom] using mul_ne_zero (path_ne m t) (path_one_ne m t)

def point (m : ℕ) (t : ℝ) : Coord →ₐ[AlgC] ℂ :=
  { IsLocalization.Away.lift denom (denom_unit m t) with
    commutes' := fun a => by
      change IsLocalization.Away.lift denom (denom_unit m t) (algebraMap AlgC Coord a) = _
      rw [IsScalarTower.algebraMap_apply AlgC AlgC[X] Coord,IsLocalization.Away.lift_eq]
      exact (aeval (path m t) : AlgC[X] →ₐ[AlgC] ℂ).commutes a }

theorem point_map (m t) (p : AlgC[X]) :
    point m t (algebraMap AlgC[X] Coord p) = aeval (path m t) p :=
  IsLocalization.Away.lift_eq denom (denom_unit m t) p

theorem curve_rank : Module.rankAtStalk (R := Coord) Ω[Coord⁄AlgC] = 1 := by
  let e := (tensorKaehlerEquivOfFormallyEtale AlgC AlgC[X] Coord).symm.trans
    ((polynomialEquiv AlgC).baseChange AlgC[X] Coord _ _)
  let e' := e.trans (Algebra.TensorProduct.rid AlgC[X] Coord Coord).toLinearEquiv
  rw [Module.rankAtStalk_eq_of_equiv e',Module.rankAtStalk_eq_finrank_of_free]
  have : Nontrivial Coord := (point 0 0).domain_nontrivial
  simp

end Ordinary
