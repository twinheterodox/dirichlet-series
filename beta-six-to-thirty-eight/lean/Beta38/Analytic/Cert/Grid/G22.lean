module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G19

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD22 : List ℚ := [(23 / 8 : ℚ), (3 : ℚ), (25 / 8 : ℚ), (13 / 4 : ℚ), (27 / 8 : ℚ), (7 / 2 : ℚ), (29 / 8 : ℚ), (15 / 4 : ℚ), (31 / 8 : ℚ), (4 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk22 : gridOk cfgD (11 / 4 : ℚ) gridD22 = true := by decide +kernel

end Beta38.Analytic.CE
