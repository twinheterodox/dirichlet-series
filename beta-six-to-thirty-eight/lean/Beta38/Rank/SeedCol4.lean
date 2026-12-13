module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry1

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec4 : Fin 34 → ℤ :=
  ![0, -293377664216078, 293377664216078, -197051364156231, 100725064096384, -36359601682505, 3954976914594, 7214369845901, -7873998237532, 5105517731499, -2346587631650, 645663431869, 83256826536, -244336879837, 182057249282, -86116248975, 23372312332, 2586290223, -7367515086, 4788199215, -1790138000, 233759745, 194857790, -163008805, 62411244, -8862035, -4370446, 3240771, -935672, 60861, 53550, -21249, 3564, -243]

def spV4 : Fin 34 → K := fun j ↦ (vec4 j : K) / 2^(15+2*4)

theorem seed_test_4 : testG 1 0 one34 (X ^ 4) = Fseed (spOf (K := K) spV4) :=
  SeedPoly.test 4 vec4 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
