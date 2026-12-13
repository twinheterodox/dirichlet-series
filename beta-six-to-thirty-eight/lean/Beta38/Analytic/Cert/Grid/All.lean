module

/- Adapted from beta-4-22-irrationality, analytic certificate generator (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.SBound
public import Beta38.Analytic.Cert.Grid.G0
public import Beta38.Analytic.Cert.Grid.G1
public import Beta38.Analytic.Cert.Grid.G2
public import Beta38.Analytic.Cert.Grid.G3
public import Beta38.Analytic.Cert.Grid.G4
public import Beta38.Analytic.Cert.Grid.G5
public import Beta38.Analytic.Cert.Grid.G6
public import Beta38.Analytic.Cert.Grid.G7
public import Beta38.Analytic.Cert.Grid.G8
public import Beta38.Analytic.Cert.Grid.G9
public import Beta38.Analytic.Cert.Grid.G10
public import Beta38.Analytic.Cert.Grid.G11
public import Beta38.Analytic.Cert.Grid.G12
public import Beta38.Analytic.Cert.Grid.G13
public import Beta38.Analytic.Cert.Grid.G14
public import Beta38.Analytic.Cert.Grid.G15
public import Beta38.Analytic.Cert.Grid.G16
public import Beta38.Analytic.Cert.Grid.G17
public import Beta38.Analytic.Cert.Grid.G18
public import Beta38.Analytic.Cert.Grid.G19
public import Beta38.Analytic.Cert.Grid.G20
public import Beta38.Analytic.Cert.Grid.G21
public import Beta38.Analytic.Cert.Grid.G22

@[expose] public section

set_option maxHeartbeats 800000

namespace Beta38.Analytic.CE

lemma chunk0 (y : ℝ) (h1 : (((0 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((7 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk0 (by simp [gridD0]) y h1
    (by rwa [show lastOf (0 : ℚ) gridD0 = (7 / 1024 : ℚ) by decide +kernel])

lemma chunk1 (y : ℝ) (h1 : (((7 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((5 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk1 (by simp [gridD1]) y h1
    (by rwa [show lastOf (7 / 1024 : ℚ) gridD1 = (5 / 256 : ℚ) by decide +kernel])

lemma chunk2 (y : ℝ) (h1 : (((5 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((27 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk2 (by simp [gridD2]) y h1
    (by rwa [show lastOf (5 / 256 : ℚ) gridD2 = (27 / 1024 : ℚ) by decide +kernel])

lemma chunk3 (y : ℝ) (h1 : (((27 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((37 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk3 (by simp [gridD3]) y h1
    (by rwa [show lastOf (27 / 1024 : ℚ) gridD3 = (37 / 1024 : ℚ) by decide +kernel])

lemma chunk4 (y : ℝ) (h1 : (((37 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((47 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk4 (by simp [gridD4]) y h1
    (by rwa [show lastOf (37 / 1024 : ℚ) gridD4 = (47 / 1024 : ℚ) by decide +kernel])

lemma chunk5 (y : ℝ) (h1 : (((47 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((57 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk5 (by simp [gridD5]) y h1
    (by rwa [show lastOf (47 / 1024 : ℚ) gridD5 = (57 / 1024 : ℚ) by decide +kernel])

lemma chunk6 (y : ℝ) (h1 : (((57 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((67 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk6 (by simp [gridD6]) y h1
    (by rwa [show lastOf (57 / 1024 : ℚ) gridD6 = (67 / 1024 : ℚ) by decide +kernel])

lemma chunk7 (y : ℝ) (h1 : (((67 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((77 / 1024 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk7 (by simp [gridD7]) y h1
    (by rwa [show lastOf (67 / 1024 : ℚ) gridD7 = (77 / 1024 : ℚ) by decide +kernel])

lemma chunk8 (y : ℝ) (h1 : (((77 / 1024 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((23 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk8 (by simp [gridD8]) y h1
    (by rwa [show lastOf (77 / 1024 : ℚ) gridD8 = (23 / 256 : ℚ) by decide +kernel])

lemma chunk9 (y : ℝ) (h1 : (((23 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((7 / 64 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk9 (by simp [gridD9]) y h1
    (by rwa [show lastOf (23 / 256 : ℚ) gridD9 = (7 / 64 : ℚ) by decide +kernel])

lemma chunk10 (y : ℝ) (h1 : (((7 / 64 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((33 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk10 (by simp [gridD10]) y h1
    (by rwa [show lastOf (7 / 64 : ℚ) gridD10 = (33 / 256 : ℚ) by decide +kernel])

lemma chunk11 (y : ℝ) (h1 : (((33 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((19 / 128 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk11 (by simp [gridD11]) y h1
    (by rwa [show lastOf (33 / 256 : ℚ) gridD11 = (19 / 128 : ℚ) by decide +kernel])

lemma chunk12 (y : ℝ) (h1 : (((19 / 128 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((43 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk12 (by simp [gridD12]) y h1
    (by rwa [show lastOf (19 / 128 : ℚ) gridD12 = (43 / 256 : ℚ) by decide +kernel])

lemma chunk13 (y : ℝ) (h1 : (((43 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((3 / 16 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk13 (by simp [gridD13]) y h1
    (by rwa [show lastOf (43 / 256 : ℚ) gridD13 = (3 / 16 : ℚ) by decide +kernel])

lemma chunk14 (y : ℝ) (h1 : (((3 / 16 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((53 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk14 (by simp [gridD14]) y h1
    (by rwa [show lastOf (3 / 16 : ℚ) gridD14 = (53 / 256 : ℚ) by decide +kernel])

lemma chunk15 (y : ℝ) (h1 : (((53 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((29 / 128 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk15 (by simp [gridD15]) y h1
    (by rwa [show lastOf (53 / 256 : ℚ) gridD15 = (29 / 128 : ℚ) by decide +kernel])

lemma chunk16 (y : ℝ) (h1 : (((29 / 128 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((63 / 256 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk16 (by simp [gridD16]) y h1
    (by rwa [show lastOf (29 / 128 : ℚ) gridD16 = (63 / 256 : ℚ) by decide +kernel])

lemma chunk17 (y : ℝ) (h1 : (((63 / 256 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((9 / 32 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk17 (by simp [gridD17]) y h1
    (by rwa [show lastOf (63 / 256 : ℚ) gridD17 = (9 / 32 : ℚ) by decide +kernel])

lemma chunk18 (y : ℝ) (h1 : (((9 / 32 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((43 / 128 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk18 (by simp [gridD18]) y h1
    (by rwa [show lastOf (9 / 32 : ℚ) gridD18 = (43 / 128 : ℚ) by decide +kernel])

lemma chunk19 (y : ℝ) (h1 : (((43 / 128 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((1 / 2 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk19 (by simp [gridD19]) y h1
    (by rwa [show lastOf (43 / 128 : ℚ) gridD19 = (1 / 2 : ℚ) by decide +kernel])

lemma chunk20 (y : ℝ) (h1 : (((1 / 2 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((3 / 2 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk20 (by simp [gridD20]) y h1
    (by rwa [show lastOf (1 / 2 : ℚ) gridD20 = (3 / 2 : ℚ) by decide +kernel])

lemma chunk21 (y : ℝ) (h1 : (((3 / 2 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((11 / 4 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk21 (by simp [gridD21]) y h1
    (by rwa [show lastOf (3 / 2 : ℚ) gridD21 = (11 / 4 : ℚ) by decide +kernel])

lemma chunk22 (y : ℝ) (h1 : (((11 / 4 : ℚ) : ℚ) : ℝ) ≤ y) (h2 : y ≤ (((4 : ℚ) : ℚ) : ℝ)) : KnotProp cfgD y :=
  gridOk_sound cfgD Sconst_le gridOk22 (by simp [gridD22]) y h1
    (by rwa [show lastOf (11 / 4 : ℚ) gridD22 = (4 : ℚ) by decide +kernel])

theorem gridAll (y : ℝ) (h0 : 0 ≤ y) (h4 : y ≤ 4) : KnotProp cfgD y := by
  have h0' : (((0 : ℚ) : ℚ) : ℝ) ≤ y := by simpa using h0
  have h4' : y ≤ (((4 : ℚ) : ℚ) : ℝ) := by simpa using h4
  rcases le_total y (((7 / 1024 : ℚ) : ℚ) : ℝ) with h0 | h0
  · exact chunk0 y h0' h0
  rcases le_total y (((5 / 256 : ℚ) : ℚ) : ℝ) with h1 | h1
  · exact chunk1 y h0 h1
  rcases le_total y (((27 / 1024 : ℚ) : ℚ) : ℝ) with h2 | h2
  · exact chunk2 y h1 h2
  rcases le_total y (((37 / 1024 : ℚ) : ℚ) : ℝ) with h3 | h3
  · exact chunk3 y h2 h3
  rcases le_total y (((47 / 1024 : ℚ) : ℚ) : ℝ) with h4 | h4
  · exact chunk4 y h3 h4
  rcases le_total y (((57 / 1024 : ℚ) : ℚ) : ℝ) with h5 | h5
  · exact chunk5 y h4 h5
  rcases le_total y (((67 / 1024 : ℚ) : ℚ) : ℝ) with h6 | h6
  · exact chunk6 y h5 h6
  rcases le_total y (((77 / 1024 : ℚ) : ℚ) : ℝ) with h7 | h7
  · exact chunk7 y h6 h7
  rcases le_total y (((23 / 256 : ℚ) : ℚ) : ℝ) with h8 | h8
  · exact chunk8 y h7 h8
  rcases le_total y (((7 / 64 : ℚ) : ℚ) : ℝ) with h9 | h9
  · exact chunk9 y h8 h9
  rcases le_total y (((33 / 256 : ℚ) : ℚ) : ℝ) with h10 | h10
  · exact chunk10 y h9 h10
  rcases le_total y (((19 / 128 : ℚ) : ℚ) : ℝ) with h11 | h11
  · exact chunk11 y h10 h11
  rcases le_total y (((43 / 256 : ℚ) : ℚ) : ℝ) with h12 | h12
  · exact chunk12 y h11 h12
  rcases le_total y (((3 / 16 : ℚ) : ℚ) : ℝ) with h13 | h13
  · exact chunk13 y h12 h13
  rcases le_total y (((53 / 256 : ℚ) : ℚ) : ℝ) with h14 | h14
  · exact chunk14 y h13 h14
  rcases le_total y (((29 / 128 : ℚ) : ℚ) : ℝ) with h15 | h15
  · exact chunk15 y h14 h15
  rcases le_total y (((63 / 256 : ℚ) : ℚ) : ℝ) with h16 | h16
  · exact chunk16 y h15 h16
  rcases le_total y (((9 / 32 : ℚ) : ℚ) : ℝ) with h17 | h17
  · exact chunk17 y h16 h17
  rcases le_total y (((43 / 128 : ℚ) : ℚ) : ℝ) with h18 | h18
  · exact chunk18 y h17 h18
  rcases le_total y (((1 / 2 : ℚ) : ℚ) : ℝ) with h19 | h19
  · exact chunk19 y h18 h19
  rcases le_total y (((3 / 2 : ℚ) : ℚ) : ℝ) with h20 | h20
  · exact chunk20 y h19 h20
  rcases le_total y (((11 / 4 : ℚ) : ℚ) : ℝ) with h21 | h21
  · exact chunk21 y h20 h21
  exact chunk22 y h21 h4'

end Beta38.Analytic.CE
