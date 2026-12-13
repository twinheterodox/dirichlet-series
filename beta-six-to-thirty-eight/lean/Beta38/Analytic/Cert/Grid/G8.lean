module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G5

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD8 : List ℚ := [(39 / 512 : ℚ), (79 / 1024 : ℚ), (5 / 64 : ℚ), (81 / 1024 : ℚ), (41 / 512 : ℚ), (21 / 256 : ℚ), (43 / 512 : ℚ), (11 / 128 : ℚ), (45 / 512 : ℚ), (23 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk8 : gridOk cfgD (77 / 1024 : ℚ) gridD8 = true := by decide +kernel

end Beta38.Analytic.CE
