module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G18

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD21 : List ℚ := [(13 / 8 : ℚ), (7 / 4 : ℚ), (15 / 8 : ℚ), (2 : ℚ), (17 / 8 : ℚ), (9 / 4 : ℚ), (19 / 8 : ℚ), (5 / 2 : ℚ), (21 / 8 : ℚ), (11 / 4 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk21 : gridOk cfgD (3 / 2 : ℚ) gridD21 = true := by decide +kernel

end Beta38.Analytic.CE
