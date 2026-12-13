module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G6

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD9 : List ℚ := [(47 / 512 : ℚ), (3 / 32 : ℚ), (49 / 512 : ℚ), (25 / 256 : ℚ), (51 / 512 : ℚ), (13 / 128 : ℚ), (53 / 512 : ℚ), (27 / 256 : ℚ), (55 / 512 : ℚ), (7 / 64 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk9 : gridOk cfgD (23 / 256 : ℚ) gridD9 = true := by decide +kernel

end Beta38.Analytic.CE
