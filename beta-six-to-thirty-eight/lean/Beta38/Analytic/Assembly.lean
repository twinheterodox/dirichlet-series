module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Assembly.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CertInterface

@[expose] public section

noncomputable section

namespace Beta38.Analytic

open Filter Topology

theorem analyticProp_mono {A A' : ℝ} (h : A ≤ A') (hA : AnalyticProp A) : AnalyticProp A' := by
  obtain ⟨E, hE, hb⟩ := hA
  refine ⟨E, hE, fun n hn rows cols => (hb n hn rows cols).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ (1000 * (n : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

theorem analyticProp_of (hcore : AnalyticCoreProp) (hcert : AnalyticCertProp) :
    AnalyticProp Asplit := by
  obtain ⟨ι, _, ξ, w, V, Lb, hw0, hw1, hV, hLb, h81, hexp⟩ := hcert
  exact analyticProp_mono hexp (hcore ι ξ w V Lb hw0 hw1 hV hLb h81)

end Beta38.Analytic
