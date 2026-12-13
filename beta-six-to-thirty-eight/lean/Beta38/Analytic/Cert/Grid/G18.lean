module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G15

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD18 : List ℚ := [(73 / 256 : ℚ), (37 / 128 : ℚ), (75 / 256 : ℚ), (19 / 64 : ℚ), (77 / 256 : ℚ), (39 / 128 : ℚ), (5 / 16 : ℚ), (41 / 128 : ℚ), (21 / 64 : ℚ), (43 / 128 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk18 : gridOk cfgD (9 / 32 : ℚ) gridD18 = true := by decide +kernel

end Beta38.Analytic.CE
