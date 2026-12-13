module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD2 : List ℚ := [(21 / 1024 : ℚ), (11 / 512 : ℚ), (45 / 2048 : ℚ), (23 / 1024 : ℚ), (47 / 2048 : ℚ), (3 / 128 : ℚ), (49 / 2048 : ℚ), (25 / 1024 : ℚ), (13 / 512 : ℚ), (27 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk2 : gridOk cfgD (5 / 256 : ℚ) gridD2 = true := by decide +kernel

end Beta38.Analytic.CE
