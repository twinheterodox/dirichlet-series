module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepTransport
public import Beta38.Rank.IndepSeed

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38 Beta38.Rank

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

theorem physL_X_pow (L : K[X] →ₗ[K] K) (k : ℕ) : physL L (X ^ k) = 4 ^ k * L (X ^ k) := by
  change L ((X ^ k).comp (C 4 * X)) = _
  rw [X_pow_comp, mul_pow, ← C_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem testRat_eq (n : ℕ) (P : K[X]) :
    testRat n P = (normConst n : K) • testG (bN n) 0 (aN n) P := by
  have hn : numPoly (K := K) n = numG (bN n) 0 := by simp [numPoly, numG]
  rw [RatFunc.smul_eq_C_mul]
  change RatFunc.C _ * (algebraMap K[X] (RatFunc K) (numPoly n * P.comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denPoly n)) =
    RatFunc.C _ * (algebraMap K[X] (RatFunc K) (numG (bN n) 0 * P.comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denG (aN n)))
  rw [hn]
  rfl

theorem rPart_eq (n : ℕ) (P : K[X]) : rPart n P = rObs (bN n) (testRat n P) := by
  unfold rPart rObs
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem cPart_eq (n j : ℕ) (P : K[X]) : cPart n j P = cObs (bN n) j (testRat n P) := by
  unfold cPart cObs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem targetLink : TargetLinkProp := by
  intro n _ i k
  refine Fin.cases ?_ (fun i' => ?_) i
  · change physL (rPart n : ℝ[X] →ₗ[ℝ] ℝ) (X ^ k.val) =
      _ * _ * obsFam (bN n) 0 (testG (bN n) 0 (aN n) (X ^ k.val))
    rw [physL_X_pow, rPart_eq, testRat_eq, map_smul, smul_eq_mul, obsFam_zero]
    ring
  · change physL (cPart n (i'.val + 3) : ℝ[X] →ₗ[ℝ] ℝ) (X ^ k.val) =
      _ * _ * obsFam (bN n) i'.succ (testG (bN n) 0 (aN n) (X ^ k.val))
    rw [physL_X_pow, cPart_eq, testRat_eq, map_smul, smul_eq_mul, obsFam_succ]
    ring

theorem profileA_bounds : ∀ i, 443 ≤ profileA i ∧ profileA i ≤ 557 := by decide

theorem profileA_sum : ∑ i, profileA i = 17979 := by decide

theorem target_admissible (n : ℕ) (hn : 1 ≤ n) : Admissible (bN n) 0 (aN n) := by
  refine ⟨le_of_lt (by norm_num), fun i => ⟨?_, ?_⟩, ?_⟩
  · have := (profileA_bounds i).1
    change 1 ≤ profileA i * n
    nlinarith
  · have := (profileA_bounds i).2
    change profileA i * n ≤ 1000 * n
    exact Nat.mul_le_mul_right n (by omega)
  · change 5 * (1000 * n) + 0 + 23 ≤ ∑ i, profileA i * n
    rw [← Finset.sum_mul, profileA_sum]
    omega

theorem normConst_ne_zero (n : ℕ) : (normConst n : ℝ) ≠ 0 := by
  rw [Rat.cast_ne_zero, normConst]
  positivity

end Beta38.Rank.IN

namespace Beta38.Rank

open Beta38.Rank.IN

theorem indep : IndepProp := by
  intro n hn
  have hfam := familyIndep_of_seed seed (bN n) (aN n) (by unfold bN; omega) (target_admissible n hn)
  rw [Fintype.linearIndependent_iff] at hfam ⊢
  intro g hg
  apply hfam g
  funext k
  have h := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, targetLink n hn] at h ⊢
  have hc : (normConst n : ℝ) * 4 ^ k.val ≠ 0 := mul_ne_zero (normConst_ne_zero n) (pow_ne_zero _ (by norm_num))
  have h' : (normConst n : ℝ) * 4 ^ k.val * ∑ i, g i * momVec (K := ℝ) (bN n) 0 (aN n) i k = 0 := by
    rw [Finset.mul_sum, ← h]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  exact (mul_eq_zero.mp h').resolve_left hc

end Beta38.Rank
