module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G7

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD10 : List ℚ := [(57 / 512 : ℚ), (29 / 256 : ℚ), (59 / 512 : ℚ), (15 / 128 : ℚ), (61 / 512 : ℚ), (31 / 256 : ℚ), (63 / 512 : ℚ), (1 / 8 : ℚ), (65 / 512 : ℚ), (33 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk10 : gridOk cfgD (7 / 64 : ℚ) gridD10 = true := by decide +kernel

end Beta38.Analytic.CE
