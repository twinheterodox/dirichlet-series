module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry0

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec3 : Fin 34 → ℤ :=
  ![0, 1127512542026198, -1127512542026198, 772289990465629, -417067438905060, 174732100249595, -45283974499234, -7488950983791, 19798688837248, -16122858629825, 9204686861130, -3897592770799, 1009774147604, 126039903063, -357669233330, 265075037605, -130143416952, 42345595307, -3966662986, -5973163285, 5122950260, -2432609635, 704337570, -37745225, -89624720, 58308825, -20299834, 3507119, 475228, -541815, 189090, -38421, 4536, -243]

def spV3 : Fin 34 → K := fun j ↦ (vec3 j : K) / 2^(15+2*3)

theorem seed_test_3 : testG 1 0 one34 (X ^ 3) = Fseed (spOf (K := K) spV3) :=
  SeedPoly.test 3 vec3 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
