module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry10

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec13 : Fin 34 → ℤ :=
  ![0, 1984818811886, -1984818811886, 917795944053, 149226923780, -618243813805, 489254726022, -113560352087, -157538616344, 190523140215, -69655833070, -46714648759, 69849215964, -22269163697, -22637803370, 23872342845, 244952240, -12039447085, 3310366350, 4988395795, -1561207220, -1844733051, 250571066, 501948767, 40869960, -79129055, -22670722, 4482807, 3183124, 352785, -116550, -41661, -5184, -243]

def spV13 : Fin 34 → K := fun j ↦ (vec13 j : K) / 2^(15+2*13)

theorem seed_test_13 : testG 1 0 one34 (X ^ 13) = Fseed (spOf (K := K) spV13) :=
  SeedPoly.test 13 vec13 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
