module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G11

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD14 : List ℚ := [(97 / 512 : ℚ), (49 / 256 : ℚ), (99 / 512 : ℚ), (25 / 128 : ℚ), (101 / 512 : ℚ), (51 / 256 : ℚ), (103 / 512 : ℚ), (13 / 64 : ℚ), (105 / 512 : ℚ), (53 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk14 : gridOk cfgD (3 / 16 : ℚ) gridD14 = true := by decide +kernel

end Beta38.Analytic.CE
