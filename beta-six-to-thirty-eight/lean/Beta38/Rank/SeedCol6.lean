module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry3

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec6 : Fin 34 → ℤ :=
  ![0, -34140666072790, 34140666072790, -21892112963855, 9643559854920, -1854569961169, -1474856717398, 1994620198725, -1354620500756, 583567414915, -88980506106, -104395078507, 116172800720, -65374222789, 18943799210, 3783919721, -8177561068, 5018690615, -1427196886, -295362505, 538825064, -264222007, 35144950, 35590371, -24641820, 4985173, 1903946, -1410325, 213472, 89445, -38682, 1431, 1620, -243]

def spV6 : Fin 34 → K := fun j ↦ (vec6 j : K) / 2^(15+2*6)

theorem seed_test_6 : testG 1 0 one34 (X ^ 6) = Fseed (spOf (K := K) spV6) :=
  SeedPoly.test 6 vec6 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
