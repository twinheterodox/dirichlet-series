module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry11

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec14 : Fin 34 → ℤ :=
  ![0, -2283272659446, 2283272659446, -958271616047, -366729427352, 884533681935, -595141147702, 18377743397, 325930612236, -274958787101, 22882435750, 143605560309, -109778652304, -17331005797, 73831376970, -23305636535, -34671370700, 21155601495, 17019120650, -8635365289, -7937855160, 1165346281, 2421845974, 348912387, -366329148, -151880715, 7993002, 18626443, 4128064, -280059, -303930, -63369, -6156, -243]

def spV14 : Fin 34 → K := fun j ↦ (vec14 j : K) / 2^(15+2*14)

theorem seed_test_14 : testG 1 0 one34 (X ^ 14) = Fseed (spOf (K := K) spV14) :=
  SeedPoly.test 14 vec14 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
