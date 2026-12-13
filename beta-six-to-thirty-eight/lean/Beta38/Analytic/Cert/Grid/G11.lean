module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G8

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD11 : List ℚ := [(67 / 512 : ℚ), (17 / 128 : ℚ), (69 / 512 : ℚ), (35 / 256 : ℚ), (71 / 512 : ℚ), (9 / 64 : ℚ), (73 / 512 : ℚ), (37 / 256 : ℚ), (75 / 512 : ℚ), (19 / 128 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk11 : gridOk cfgD (33 / 256 : ℚ) gridD11 = true := by decide +kernel

end Beta38.Analytic.CE
