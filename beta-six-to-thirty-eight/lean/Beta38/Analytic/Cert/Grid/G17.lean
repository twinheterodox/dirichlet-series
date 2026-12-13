module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G14

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD17 : List ℚ := [(127 / 512 : ℚ), (1 / 4 : ℚ), (65 / 256 : ℚ), (33 / 128 : ℚ), (67 / 256 : ℚ), (17 / 64 : ℚ), (69 / 256 : ℚ), (35 / 128 : ℚ), (71 / 256 : ℚ), (9 / 32 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk17 : gridOk cfgD (63 / 256 : ℚ) gridD17 = true := by decide +kernel

end Beta38.Analytic.CE
