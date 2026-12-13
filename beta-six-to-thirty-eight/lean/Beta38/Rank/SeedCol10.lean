module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry7

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec10 : Fin 34 → ℤ :=
  ![0, -2932178382950, 2932178382950, -1636485935775, 340793488600, 366804460575, -486307911750, 292673485749, -60857803396, -67049688525, 81826717270, -40489350075, -336839904, 16201306731, -11768763910, 2034322905, 3067254820, -2631403449, 398325786, 703012935, -451067560, -45860775, 147412582, -23352333, -31526700, 8148645, 5213690, -1236165, -667760, 84405, 56790, 135, -2268, -243]

def spV10 : Fin 34 → K := fun j ↦ (vec10 j : K) / 2^(15+2*10)

theorem seed_test_10 : testG 1 0 one34 (X ^ 10) = Fseed (spOf (K := K) spV10) :=
  SeedPoly.test 10 vec10 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
