module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G0

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD3 : List ℚ := [(7 / 256 : ℚ), (29 / 1024 : ℚ), (15 / 512 : ℚ), (31 / 1024 : ℚ), (1 / 32 : ℚ), (33 / 1024 : ℚ), (17 / 512 : ℚ), (35 / 1024 : ℚ), (9 / 256 : ℚ), (37 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk3 : gridOk cfgD (27 / 1024 : ℚ) gridD3 = true := by decide +kernel

end Beta38.Analytic.CE
