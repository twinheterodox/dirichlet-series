module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry13

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec16 : Fin 34 → ℤ :=
  ![0, -4598412933310, 4598412933310, -1413771500535, -1770869932240, 2594909339783, -1058346722094, -943261340195, 1514358266452, -435578820165, -836250891058, 839146081229, 223004048280, -757009505357, 4558566130, 613503849921, 139694965052, -285306024865, -166531708926, 38911773535, 64813148480, 14761387185, -8311049330, -5673058805, -727447620, 486715037, 242253314, 34189875, -7533032, -4433235, -966402, -118449, -8100, -243]

def spV16 : Fin 34 → K := fun j ↦ (vec16 j : K) / 2^(15+2*16)

theorem seed_test_16 : testG 1 0 one34 (X ^ 16) = Fseed (spOf (K := K) spV16) :=
  SeedPoly.test 16 vec16 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
