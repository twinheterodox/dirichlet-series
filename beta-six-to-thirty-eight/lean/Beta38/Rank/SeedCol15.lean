module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry12

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec15 : Fin 34 → ℤ :=
  ![0, 3016731514150, -3016731514150, 1112945402285, 790840709580, -1422519935285, 782092274830, 222265043937, -682374793168, 390993197135, 158190067770, -364833072095, 116222832388, 184771955943, -158076651970, -77368713355, 118027517880, 54690622939, -49273761146, -35725400805, 6410913860, 12248379725, 2352178930, -1723927065, -941880000, -45402935, 99011030, 34018463, 1792108, -1749255, -582030, -88965, -7128, -243]

def spV15 : Fin 34 → K := fun j ↦ (vec15 j : K) / 2^(15+2*15)

theorem seed_test_15 : testG 1 0 one34 (X ^ 15) = Fseed (spOf (K := K) spV15) :=
  SeedPoly.test 15 vec15 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
