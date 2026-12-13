module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry4

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec7 : Fin 34 → ℤ :=
  ![0, 14853546362950, -14853546362950, 9263846611149, -3674146859348, 224483964139, 1085142074478, -1089592144639, 623727134480, -189934923537, -41869617254, 98799233217, -69548893596, 25536652935, 1369233822, -8851562091, 6188413848, -1871546949, -453346650, 803049723, -377483164, 18719277, 78939154, -43036217, 2914656, 6959657, -2883466, -198657, 416524, -59559, -26478, 6939, 648, -243]

def spV7 : Fin 34 → K := fun j ↦ (vec7 j : K) / 2^(15+2*7)

theorem seed_test_7 : testG 1 0 one34 (X ^ 7) = Fseed (spOf (K := K) spV7) :=
  SeedPoly.test 7 vec7 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
