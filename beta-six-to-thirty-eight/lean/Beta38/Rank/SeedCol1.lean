module

public import Beta38.Rank.SeedPoly

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec1 : Fin 34 → ℤ :=
  ![0, 32085014756114590, -32085014756114590, 22730038281060645, -13375061806006700, 6762729680099203, -2893041903338154, 957160921368665, -146249179835848, -108471919452825, 135722018527522, -95902184979911, 52835293687020, -23906502866497, 8603824463270, -2015254457235, -161071318400, 545146014115, -401151178050, 207639587555, -84192421252, 26076024021, -4859177750, -650266833, 1133499000, -643798479, 260201582, -83172345, 21496324, -4453215, 716778, -84429, 6480, -243]

def spV1 : Fin 34 → K := fun j ↦ (vec1 j : K) / 2^(15+2*1)

theorem seed_test_1 : testG 1 0 one34 (X ^ 1) = Fseed (spOf (K := K) spV1) :=
  SeedPoly.test 1 vec1 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
