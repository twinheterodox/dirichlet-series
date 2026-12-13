module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepSeed.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.SeedData
public import Beta38.Rank.SeedCol11

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem seed_col_11 (i : Fin 18) :
    momVec (K := K) 1 0 one34 i 11 = (seedMz i 11 : K) / (seedDM : K) := by
  change obsFam 1 i (testG 1 0 one34 (X ^ 11)) = _
  rw [seed_test_11]
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [obsFam_zero, rObs_Fseed, sum_spOf spV11 (fun l s => s * wRc l)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, spV11, vec11, wRc, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, seedMz, seedDM]
    norm_num [Nat.choose]
  · rw [obsFam_succ, cObs_Fseed _ _ (by omega) (by have := i'.isLt; omega)]
    fin_cases i' <;> simp [spOf, spV11, vec11, seedMz, seedDM, Nat.choose] <;> norm_num

end Beta38.Rank.IN
