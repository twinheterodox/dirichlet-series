module

public import Beta38.Rank.SeedPoly
public import Beta38.Rank.SeedEntry16

@[expose] public section
noncomputable section
namespace Beta38.Rank.IN
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vec19 : Fin 34 → ℤ :=
  ![0, 41624008209302, -41624008209302, 191895185949, 41240217837404, -35797347828805, -16520505211746, 53057394499921, -11157373251392, -65983967108097, 29319496942730, 114626766599633, 57663025406292, -39498061883369, -58249169430898, -18745912553115, 10807438714312, 12005059326443, 3420584654454, -1097469400277, -1230036503500, -376233955107, 22062931042, 60036503031, 22397753136, 2982755865, -763964794, -506823441, -139658468, -24491319, -2912670, -230229, -11016, -243]

def spV19 : Fin 34 → K := fun j ↦ (vec19 j : K) / 2^(15+2*19)

theorem seed_test_19 : testG 1 0 one34 (X ^ 19) = Fseed (spOf (K := K) spV19) :=
  SeedPoly.test 19 vec19 (by unfold SeedPoly.check;decide +kernel)

end Beta38.Rank.IN
