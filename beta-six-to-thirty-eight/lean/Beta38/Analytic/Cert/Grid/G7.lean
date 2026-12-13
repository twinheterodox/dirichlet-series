module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Grid.G4

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

def gridD7 : List ℚ := [(17 / 256 : ℚ), (69 / 1024 : ℚ), (35 / 512 : ℚ), (71 / 1024 : ℚ), (9 / 128 : ℚ), (73 / 1024 : ℚ), (37 / 512 : ℚ), (75 / 1024 : ℚ), (19 / 256 : ℚ), (77 / 1024 : ℚ)]

set_option maxRecDepth 100000 in
theorem gridOk7 : gridOk cfgD (67 / 1024 : ℚ) gridD7 = true := by decide +kernel

end Beta38.Analytic.CE
