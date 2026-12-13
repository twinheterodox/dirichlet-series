module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G16

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD19 : List ℚ := [(11 / 32 : ℚ), (45 / 128 : ℚ), (23 / 64 : ℚ), (3 / 8 : ℚ), (25 / 64 : ℚ), (13 / 32 : ℚ), (27 / 64 : ℚ), (7 / 16 : ℚ), (15 / 32 : ℚ), (1 / 2 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk19 : gridOk cfgD (43 / 128 : ℚ) gridD19 = true := by decide +kernel

end Beta38.Analytic.CE
