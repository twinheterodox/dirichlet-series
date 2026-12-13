module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepSeed.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.SeedEntry0
public import Beta38.Rank.SeedEntry1
public import Beta38.Rank.SeedEntry2
public import Beta38.Rank.SeedEntry3
public import Beta38.Rank.SeedEntry4
public import Beta38.Rank.SeedEntry5
public import Beta38.Rank.SeedEntry6
public import Beta38.Rank.SeedEntry7
public import Beta38.Rank.SeedEntry8
public import Beta38.Rank.SeedEntry9
public import Beta38.Rank.SeedEntry10
public import Beta38.Rank.SeedEntry11
public import Beta38.Rank.SeedEntry12
public import Beta38.Rank.SeedEntry13
public import Beta38.Rank.SeedEntry14
public import Beta38.Rank.SeedEntry15
public import Beta38.Rank.SeedEntry16
public import Beta38.Rank.SeedEntry17
public import Beta38.Rank.SeedEntry18
public import Beta38.Rank.SeedEntry19

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem seed_entries (i : Fin 18) (k : Fin 20) :
    momVec (K := K) 1 0 one34 i k = (seedMz i k : K) / (seedDM : K) := by
  fin_cases k
  · exact seed_col_0 i
  · exact seed_col_1 i
  · exact seed_col_2 i
  · exact seed_col_3 i
  · exact seed_col_4 i
  · exact seed_col_5 i
  · exact seed_col_6 i
  · exact seed_col_7 i
  · exact seed_col_8 i
  · exact seed_col_9 i
  · exact seed_col_10 i
  · exact seed_col_11 i
  · exact seed_col_12 i
  · exact seed_col_13 i
  · exact seed_col_14 i
  · exact seed_col_15 i
  · exact seed_col_16 i
  · exact seed_col_17 i
  · exact seed_col_18 i
  · exact seed_col_19 i

theorem seed_gen : LinearIndependent K (momVec (K := K) 1 0 one34) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hk : ∀ k, ∑ i, g i * momVec (K := K) 1 0 one34 i k = 0 := fun k => by
    have := congrFun hg k
    simpa [Finset.sum_apply] using this
  have hcol : ∀ i, ∑ k, momVec (K := K) 1 0 one34 i k * (seedNz k j : K) =
      if i = j then (seedDz : K) / seedDM else 0 := by
    intro i
    have hcK : ((∑ k, seedMz i k * seedNz k j : ℤ) : K) = ((if i = j then seedDz else 0 : ℤ) : K) := by
      rw [seed_check i j]
    push_cast at hcK
    simp_rw [seed_entries]
    rw [show ∑ k, (seedMz i k : K) / seedDM * seedNz k j = (∑ k, (seedMz i k : K) * seedNz k j) / seedDM by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun k _ => by ring), hcK]
    split_ifs <;> simp
  have h1 : ∑ k, (∑ i, g i * momVec (K := K) 1 0 one34 i k) * (seedNz k j : K) = 0 := by simp [hk]
  have h3 : ∑ k, (∑ i, g i * momVec (K := K) 1 0 one34 i k) * (seedNz k j : K) =
      ∑ i, g i * ∑ k, momVec (K := K) 1 0 one34 i k * (seedNz k j : K) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [h3] at h1
  simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  have hne : (seedDz : K) / seedDM ≠ 0 := by norm_num [seedDz, seedDM]
  exact (mul_eq_zero.mp h1).resolve_right hne

theorem seed : SeedProp := seed_gen (K := ℝ)

end Beta38.Rank.IN
