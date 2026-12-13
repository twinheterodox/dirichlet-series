module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry8

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec11 : Fin 34 → ℤ :=
  ![0, 2250591405750, -2250591405750, 1193905860925, -137220316100, -407733243429, 440954817662, -218956481935, -1749688416, 98299780255, -81478042646, 22968517233, 17393331380, -22736457289, 8637546990, 3777728389, -5865055832, 1773951435, 1406107286, -1284700405, -44860332, 450380221, -72103550, -116864553, 21922640, 24058745, -2402010, -3569585, -102980, 312105, 48258, -9909, -3240, -243]

def spV11 : Fin 34 → K := fun j ↦ (vec11 j : K) / 2^(15+2*11)

theorem seed_test_11 : testG 1 0 one34 (X ^ 11) = Fseed (spOf (K := K) spV11) :=
  SeedPoly.test 11 vec11 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
