module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G13

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD16 : List ℚ := [(117 / 512 : ℚ), (59 / 256 : ℚ), (119 / 512 : ℚ), (15 / 64 : ℚ), (121 / 512 : ℚ), (61 / 256 : ℚ), (123 / 512 : ℚ), (31 / 128 : ℚ), (125 / 512 : ℚ), (63 / 256 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk16 : gridOk cfgD (29 / 128 : ℚ) gridD16 = true := by decide +kernel

end Beta38.Analytic.CE
