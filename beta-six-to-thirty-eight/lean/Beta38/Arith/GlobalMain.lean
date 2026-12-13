module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalFinal
public import Beta38.Arith.GlobalChain
public import Beta38.Analytic.CertInterface

@[expose] public section

namespace Beta38.Arith

open Beta38.Arith.GL

noncomputable def Qodd : ℝ := -1547 / 10

theorem Qodd_gap : Analytic.Asplit < Qodd - 20 * Analytic.Cc * Real.log 2 := by
  have h := Real.log_two_lt_d9
  simp only [Analytic.Asplit, Analytic.Cc, Qodd]
  norm_num at h ⊢
  linarith

theorem oddSum (hL : LocalProp) (hS : SmallPrimeProp) : OddSumProp Qodd := by
  unfold Qodd
  apply oddSum_of_lower hS (chainS allChunks) (by rw [allChunks_sum]; norm_num)
  intro z
  have h := (chain_lower hL z allChunks 200000 allChunks_ok).2
  rwa [allChunks_end] at h

end Beta38.Arith
