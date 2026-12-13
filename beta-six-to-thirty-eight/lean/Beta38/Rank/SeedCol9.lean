module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry6

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec9 : Fin 34 → ℤ :=
  ![0, 4376538054014, -4376538054014, 2549358944773, -722179835532, -324281384605, 590024715638, -417253254343, 148170097496, 29311587527, -81568562750, 57478243737, -16629423732, -7862474721, 11935620678, -5919675315, -6420832, 1994920387, -1226501474, 69920515, 336286300, -178013195, -18825270, 51863375, -10303912, -8500015, 3194318, 967847, -463004, -87999, 36810, 6291, -1296, -243]

def spV9 : Fin 34 → K := fun j ↦ (vec9 j : K) / 2^(15+2*9)

theorem seed_test_9 : testG 1 0 one34 (X ^ 9) = Fseed (spOf (K := K) spV9) :=
  SeedPoly.test 9 vec9 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
