module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD0 : List ℚ := [(1 / 1024 : ℚ), (1 / 512 : ℚ), (5 / 2048 : ℚ), (3 / 1024 : ℚ), (7 / 2048 : ℚ), (1 / 256 : ℚ), (9 / 2048 : ℚ), (5 / 1024 : ℚ), (3 / 512 : ℚ), (7 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk0 : gridOk cfgD (0 : ℚ) gridD0 = true := by decide +kernel

end Beta38.Analytic.CE
