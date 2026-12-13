module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry15

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec18 : Fin 34 → ℤ :=
  ![0, -16890913874822, 16890913874822, -2262183353791, -12366547167240, 12980066802175, 421624448986, -12615978106731, 8380445691548, 8037897460115, -12922352195850, -5583113946203, 16143576230848, 13908893905611, -3529031611750, -9822707335495, -3857327119292, 1626525814887, 2039665643514, 554967734375, -209737981640, -203371302023, -51703328442, 8487665171, 9953899700, 2933309765, 177653594, -165292069, -70112528, -15270315, -2116170, -189081, -10044, -243]

def spV18 : Fin 34 → K := fun j ↦ (vec18 j : K) / 2^(15+2*18)

theorem seed_test_18 : testG 1 0 one34 (X ^ 18) = Fseed (spOf (K := K) spV18) :=
  SeedPoly.test 18 vec18 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
