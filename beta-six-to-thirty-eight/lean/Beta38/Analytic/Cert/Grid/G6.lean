module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G3

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD6 : List ℚ := [(29 / 512 : ℚ), (59 / 1024 : ℚ), (15 / 256 : ℚ), (61 / 1024 : ℚ), (31 / 512 : ℚ), (63 / 1024 : ℚ), (1 / 16 : ℚ), (65 / 1024 : ℚ), (33 / 512 : ℚ), (67 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk6 : gridOk cfgD (57 / 1024 : ℚ) gridD6 = true := by decide +kernel

end Beta38.Analytic.CE
