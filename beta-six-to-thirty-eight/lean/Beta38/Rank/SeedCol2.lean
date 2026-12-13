module

public import Beta38.Rank.SeedPoly

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec2 : Fin 34 → ℤ :=
  ![0, -5334891144101190, 5334891144101190, -3719290222569343, 2103689301037496, -980794247778753, 350605062793114, -61723475786027, -37248783537060, 50807414737619, -36545546644042, 19812978302181, -8375419925888, 2447777157643, -101478639270, -478955674375, 414908025860, -228900347865, 92637487162, -24826001369, 674963832, 4038245689, -2926249082, 1308535251, -400888588, 64318469, 13497498, -14999909, 6550576, -1923819, 404982, -59481, 5508, -243]

def spV2 : Fin 34 → K := fun j ↦ (vec2 j : K) / 2^(15+2*2)

theorem seed_test_2 : testG 1 0 one34 (X ^ 2) = Fseed (spOf (K := K) spV2) :=
  SeedPoly.test 2 vec2 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
