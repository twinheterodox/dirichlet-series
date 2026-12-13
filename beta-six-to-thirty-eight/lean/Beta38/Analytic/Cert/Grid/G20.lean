module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G17

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD20 : List ℚ := [(9 / 16 : ℚ), (5 / 8 : ℚ), (11 / 16 : ℚ), (3 / 4 : ℚ), (7 / 8 : ℚ), (1 : ℚ), (9 / 8 : ℚ), (5 / 4 : ℚ), (11 / 8 : ℚ), (3 / 2 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk20 : gridOk cfgD (1 / 2 : ℚ) gridD20 = true := by decide +kernel

end Beta38.Analytic.CE
