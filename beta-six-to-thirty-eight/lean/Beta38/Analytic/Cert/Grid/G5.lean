module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G2

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD5 : List ℚ := [(3 / 64 : ℚ), (49 / 1024 : ℚ), (25 / 512 : ℚ), (51 / 1024 : ℚ), (13 / 256 : ℚ), (53 / 1024 : ℚ), (27 / 512 : ℚ), (55 / 1024 : ℚ), (7 / 128 : ℚ), (57 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk5 : gridOk cfgD (47 / 1024 : ℚ) gridD5 = true := by decide +kernel

end Beta38.Analytic.CE
