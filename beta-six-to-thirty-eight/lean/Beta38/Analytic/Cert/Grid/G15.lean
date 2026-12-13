module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G12

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD15 : List ℚ := [(107 / 512 : ℚ), (27 / 128 : ℚ), (109 / 512 : ℚ), (55 / 256 : ℚ), (111 / 512 : ℚ), (7 / 32 : ℚ), (113 / 512 : ℚ), (57 / 256 : ℚ), (115 / 512 : ℚ), (29 / 128 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk15 : gridOk cfgD (53 / 256 : ℚ) gridD15 = true := by decide +kernel

end Beta38.Analytic.CE
