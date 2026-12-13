module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry5

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec8 : Fin 34 → ℤ :=
  ![0, -7505252644254, 7505252644254, -4534804969687, 1564357295120, 206683683495, -778317966158, 645576699133, -303491028684, 37783540315, 75131741230, -77249729427, 38074653432, -4392660141, -9283359150, 8415905505, -3111160548, -472734657, 1248919586, -632005825, 13150560, 162331025, -81547090, -3538965, 19219420, -5368835, -2011998, 1229203, 72376, -137715, 3870, 8559, -324, -243]

def spV8 : Fin 34 → K := fun j ↦ (vec8 j : K) / 2^(15+2*8)

theorem seed_test_8 : testG 1 0 one34 (X ^ 8) = Fseed (spOf (K := K) spV8) :=
  SeedPoly.test 8 vec8 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
