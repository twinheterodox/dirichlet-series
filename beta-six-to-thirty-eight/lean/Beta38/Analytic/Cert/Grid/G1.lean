module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD1 : List ℚ := [(1 / 128 : ℚ), (5 / 512 : ℚ), (3 / 256 : ℚ), (7 / 512 : ℚ), (15 / 1024 : ℚ), (1 / 64 : ℚ), (17 / 1024 : ℚ), (9 / 512 : ℚ), (19 / 1024 : ℚ), (5 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk1 : gridOk cfgD (7 / 1024 : ℚ) gridD1 = true := by decide +kernel

end Beta38.Analytic.CE
