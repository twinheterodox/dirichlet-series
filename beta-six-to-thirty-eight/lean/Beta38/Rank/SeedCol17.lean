module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry14

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec17 : Fin 34 → ℤ :=
  ![0, 8140152797790, -8140152797790, 1882386129637, 4375380538516, -5411522909373, 1226040982934, 3371856444953, -3572960578440, -423998059481, 3412349626978, -1296875747079, -2786799708628, 1715240158847, 3017353826022, 31059610669, -1667655970112, -795785766429, 248367979134, 357209916195, 90614499900, -41175045355, -33913075030, -6635989137, 2188425784, 1592487793, 348880686, -13675193, -29131580, -8772639, -1472598, -151821, -9072, -243]

def spV17 : Fin 34 → K := fun j ↦ (vec17 j : K) / 2^(15+2*17)

theorem seed_test_17 : testG 1 0 one34 (X ^ 17) = Fseed (spOf (K := K) spV17) :=
  SeedPoly.test 17 vec17 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
