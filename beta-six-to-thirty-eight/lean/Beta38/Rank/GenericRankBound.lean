module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/GenericRankBound.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.GenericHankel

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

variable {K : Type*} [Field K]

def pearsonTestMap (B : K[X]) (U : K[X] →ₗ[K] K) : K[X] →ₗ[K] K where
  toFun q := U (B * q.comp ((X + 1) ^ 2))
  map_add' f g := by simp [Polynomial.add_comp, mul_add]
  map_smul' a f := by simp [Polynomial.smul_comp]

theorem linearFunctional_zero_of_powers (L : K[X] →ₗ[K] K)
    (h : ∀ j : ℕ, L (X ^ j) = 0) : L = 0 := by
  apply LinearMap.ext
  intro q
  rw [q.as_sum_range_C_mul_X_pow, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Polynomial.smul_eq_C_mul, map_smul, h j, smul_zero]

theorem recurrenceExtension_pearson_tests [CharZero K]
    (L : K[X] →ₗ[K] K) (B : K[X]) (hB : B.natDegree ≤ 41)
    {p : K[X]} (hp : p.Monic) (m r : ℕ)
    (hs : p.natDegree ≤ r) (hr : r + 10 ≤ m)
    (hann : ∀ j ≤ 2 * m - r, L (p * X ^ j) = 0)
    (hrel : ∀ j : ℕ, j + 20 ≤ 2 * m → L (pearsonOp B (X ^ j)) = 0) :
    ∀ j < 2 * p.natDegree,
      oddLift (recurrenceExtension L p) (B * ((X + 1) ^ 2) ^ j) = 0 := by
  intro j hj
  apply pearsonOp_test_zero
  rw [recurrenceExtension_agrees L hp (2 * m - r) hann]
  · apply hrel j
    omega
  · have hd := pearsonOp_monomial_degree B hB j
    omega

theorem recurrenceExtension_isFinitePearson [CharZero K]
    (L : K[X] →ₗ[K] K) (B : K[X]) (hB : B.natDegree ≤ 41)
    {p : K[X]} (hp : p.Monic) (m r : ℕ)
    (hs : p.natDegree ≤ r) (hr : r + 10 ≤ m)
    (hann : ∀ j ≤ 2 * m - r, L (p * X ^ j) = 0)
    (hrel : ∀ j : ℕ, j + 20 ≤ 2 * m → L (pearsonOp B (X ^ j)) = 0) :
    IsFinitePearson B (oddLift (recurrenceExtension L p)) := by
  have hfinite := recurrenceExtension_annihilates L hp
  refine ⟨⟨expand K 2 p, (hp.expand (by decide : 0 < 2)).ne_zero,
    oddLift_annihilator _ p hfinite⟩, oddLift_reflect _, ?_⟩
  have hinit := recurrenceExtension_pearson_tests L B hB hp m r hs hr hann hrel
  have hall := oddLift_propagates_tests (recurrenceExtension L p) hp hfinite
    B ((X + 1) ^ 2) hinit
  have hmap : pearsonTestMap B (oddLift (recurrenceExtension L p)) = 0 := by
    apply linearFunctional_zero_of_powers
    intro j
    simpa [pearsonTestMap] using hall j
  intro q
  exact LinearMap.congr_fun hmap q

theorem finitePearson_initial_agreement
    (L : K[X] →ₗ[K] K) {p : K[X]} (hp : p.Monic) (m r : ℕ)
    (hr : r + 10 ≤ m)
    (hann : ∀ j ≤ 2 * m - r, L (p * X ^ j) = 0) :
    ∀ j ≤ 19,
      oddLift (recurrenceExtension L p) (X * expand K 2 (X ^ j)) = L (X ^ j) := by
  intro j hj
  rw [oddLift_X_expand]
  apply recurrenceExtension_agrees L hp (2 * m - r) hann
  simp only [Polynomial.natDegree_X_pow]
  omega

theorem hankel_rank_bound_of_finite_exclusion [CharZero K] (L : K[X] →ₗ[K] K) (B : K[X]) (m : ℕ)
    (hB : B.natDegree ≤ 41)
    (hrel : ∀ j : ℕ, j + 20 ≤ 2 * m → L (pearsonOp B (X ^ j)) = 0)
    (hexclusion : ∀ U : K[X] →ₗ[K] K, IsFinitePearson B U →
      liftedInitialMoments U ≠ initialMoments L) :
    m + 1 - 10 ≤ (momentHankel L m).rank := by
  by_contra hcon
  set r := (momentHankel L m).rank with hrdef
  have hr : r + 10 ≤ m := by omega
  obtain ⟨p, hp, hs, hann⟩ := hankel_short_annihilator L m r (by omega) (le_refl _)
  have hfinite := recurrenceExtension_isFinitePearson L B hB hp m r hs hr hann hrel
  apply hexclusion (oddLift (recurrenceExtension L p)) hfinite
  funext j
  exact finitePearson_initial_agreement L hp m r hr hann j.val (by omega)

end Beta38.Rank
