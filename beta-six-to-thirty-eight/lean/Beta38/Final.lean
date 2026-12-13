module

public import Beta38.Main
public import Beta38.Rank
public import Beta38.Arith.Assembly
public import Beta38.Arith.TwoAdicMain
public import Beta38.Arith.LocalMain
public import Beta38.Arith.GlobalMain
public import Beta38.Analytic.Assembly
public import Beta38.Analytic.CoreMain
public import Beta38.Analytic.CertMain

@[expose] public section

namespace Beta38

open Analytic Arith

theorem analyticProp : AnalyticProp Asplit := analyticProp_of analyticCore analyticCert

theorem arithOddSum : OddSumProp Qodd := oddSum localBound smallPrime

theorem oneOfBeta6To38 : OneOfBeta6To38 := by
  let P := (Asplit + (Qodd - 20 * Cc * Real.log 2)) / 2
  have hP : P < Qodd - 20 * Cc * Real.log 2 := by unfold P; linarith only [Qodd_gap]
  have hA : Asplit < P := by unfold P; linarith only [Qodd_gap]
  exact oneOfBeta6To38_of_props Asplit P hA rankProp analyticProp
    (arithProp_of hP Ident.ratIdent twoAdic arithOddSum)

end Beta38
