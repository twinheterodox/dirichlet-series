module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G9

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD12 : List ℚ := [(77 / 512 : ℚ), (39 / 256 : ℚ), (79 / 512 : ℚ), (5 / 32 : ℚ), (81 / 512 : ℚ), (41 / 256 : ℚ), (83 / 512 : ℚ), (21 / 128 : ℚ), (85 / 512 : ℚ), (43 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk12 : gridOk cfgD (19 / 128 : ℚ) gridD12 = true := by decide +kernel

end Beta38.Analytic.CE
