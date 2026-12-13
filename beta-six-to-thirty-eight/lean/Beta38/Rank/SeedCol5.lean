module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry2

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec5 : Fin 34 → ℤ :=
  ![0, 91927536023310, -91927536023310, 60410485499285, -28893434975260, 8317785359475, 1316463348070, -3859552178231, 3161722161864, -1698179067625, 569093401970, 1343218665, -165861695684, 139427121391, -68918497290, 17718161245, 4247412880, -7730973261, 4624729774, -1437313805, -75667860, 361155685, -207532454, 51188031, 9481320, -13380735, 4849950, -258473, -478028, 190065, -17190, -7965, 2592, -243]

def spV5 : Fin 34 → K := fun j ↦ (vec5 j : K) / 2^(15+2*5)

theorem seed_test_5 : testG 1 0 one34 (X ^ 5) = Fseed (spOf (K := K) spV5) :=
  SeedPoly.test 5 vec5 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
