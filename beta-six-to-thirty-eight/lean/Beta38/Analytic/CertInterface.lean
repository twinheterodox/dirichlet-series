module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/CertInterface.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Analytic

open Set

def Asplit : ℝ := -220

def AnalyticCertProp : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (V : ℝ → ℝ) (Lb : ℝ),
    (∀ s l, 0 ≤ w s l) ∧ (∀ s, ∑ l, w s l = 1) ∧
    ContinuousOn V (Icc 0 Cc) ∧ (∀ s ∈ Icc 0 Cc, Lb ≤ V s) ∧
    (∀ s ∈ Icc 0 Cc, ∀ y : ℝ, 0 ≤ y →
      Gfun y - Real.pi * y + s * potential ξ (w s) (zPt y ^ 2) ≤ V s) ∧
    exponent V ≤ Asplit

end Beta38.Analytic
