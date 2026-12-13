module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry9

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec12 : Fin 34 → ℤ :=
  ![0, -1976150773550, 1976150773550, -985908377191, -4334019168, 480260099479, -441869863742, 167243885421, 65537262020, -135738321397, 79969351806, 1596013597, -39002309816, 26924644227, 288237218, -12586689199, 6855179052, 2259578959, -3912135662, 337379151, 1468246352, -305492191, -451871202, 67060987, 108549580, 172365, -17092270, -2733085, 1338472, 465501, -4338, -23841, -4212, -243]

def spV12 : Fin 34 → K := fun j ↦ (vec12 j : K) / 2^(15+2*12)

theorem seed_test_12 : testG 1 0 one34 (X ^ 12) = Fseed (spOf (K := K) spV12) :=
  SeedPoly.test 12 vec12 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
