module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G1

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD4 : List ℚ := [(19 / 512 : ℚ), (39 / 1024 : ℚ), (5 / 128 : ℚ), (41 / 1024 : ℚ), (21 / 512 : ℚ), (43 / 1024 : ℚ), (11 / 256 : ℚ), (45 / 1024 : ℚ), (23 / 512 : ℚ), (47 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk4 : gridOk cfgD (37 / 1024 : ℚ) gridD4 = true := by decide +kernel

end Beta38.Analytic.CE
