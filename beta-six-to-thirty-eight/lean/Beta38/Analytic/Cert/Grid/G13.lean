module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G10

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD13 : List ℚ := [(87 / 512 : ℚ), (11 / 64 : ℚ), (89 / 512 : ℚ), (45 / 256 : ℚ), (91 / 512 : ℚ), (23 / 128 : ℚ), (93 / 512 : ℚ), (47 / 256 : ℚ), (95 / 512 : ℚ), (3 / 16 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk13 : gridOk cfgD (43 / 256 : ℚ) gridD13 = true := by decide +kernel

end Beta38.Analytic.CE
