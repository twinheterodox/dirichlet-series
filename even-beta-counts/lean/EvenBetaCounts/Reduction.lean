module

public import EvenBetaCounts.Cancellation
public import EvenBetaCounts.PrimeSeparation

@[expose] public section

namespace EvenBetaCounts

open Filter
open scoped Topology

/-- The count is indexed by `1, …, s / 2`, not by the values themselves. -/
def betaIndices (s : ℕ) : Finset ℕ := Finset.Icc 1 (s / 2)

def oddAtTop : Filter ℕ := atTop ⊓ 𝓟 {n | Odd n}

/-- The inputs to the final contradiction. These are hypotheses, not claims
that the paper's rational functions satisfy them. -/
structure CountForms (s k : ℕ) where
  q : ℕ → Fin (k + 1) → ℚ
  rho : ℕ → ℕ → ℚ
  δ : ℕ → ℕ
  tau : ℕ
  cutoff : ℕ
  modulus : ℕ
  modulus_ne : modulus ≠ 0
  δ_pos : ∀ n, Odd n → 0 < δ n
  q_integral : ∀ n, Odd n → ∀ b, ∃ z : ℤ, (z : ℚ) = (δ n : ℚ) * q n b
  rho_integral : ∀ n, Odd n → ∀ j ∈ betaIndices s,
    ∃ z : ℤ, (z : ℚ) = (δ n : ℚ) * rho n j
  seed_zero : ∀ b : Fin k, q 1 b.castSucc = 0
  seed_ne : q 1 (Fin.last k) ≠ 0
  small : ∀ b, Tendsto (fun n ↦ (δ n : ℝ) * ((q n b : ℝ) +
    ∑ j ∈ betaIndices s, ((b.val + 1 : ℕ) : ℝ) ^ (2 * j) * (rho n j : ℝ) * beta (2 * j)))
    oddAtTop (𝓝 0)
  prime_q : ∀ (p : ℕ) [Fact p.Prime], cutoff ≤ p → p ≡ 1 [MOD modulus] → ∃ u : ℚ_[p], ‖u‖ = 1 ∧
    ∀ b, ‖(p : ℚ_[p]) ^ tau * (q p b : ℚ_[p]) - u * (q 1 b : ℚ_[p])‖ < 1
  prime_rho : ∀ (p : ℕ) [Fact p.Prime], cutoff ≤ p → p ≡ 1 [MOD modulus] → ∀ j ∈ betaIndices s,
    ‖(p : ℚ_[p]) ^ tau * (rho p j : ℚ_[p])‖ < 1

private theorem frequently_oddAtTop {P : ℕ → Prop}
    (h : ∃ᶠ n in atTop, Odd n ∧ P n) : ∃ᶠ n in oddAtTop, P n := by
  rw [Filter.Frequently] at h ⊢
  intro hn
  change ∀ᶠ n in atTop ⊓ 𝓟 {n | Odd n}, ¬P n at hn
  rw [Filter.eventually_inf_principal] at hn
  apply h
  exact hn.mono (fun _ hn hnp ↦ hn hnp.1 hnp.2)

/-- Section 7: cancel a set of `k` exponents containing the irrational values.
Only the remaining values are used in the common-denominator argument. -/
theorem count_of_countForms {s k : ℕ} (hs : k ≤ s / 2) (f : CountForms s k) :
    k + 1 ≤ irrationalCount s := by
  classical
  by_contra hcount
  have hbad : ((betaIndices s).filter (fun j ↦ Irrational (beta (2 * j)))).card ≤ k := by
    change irrationalCount s ≤ k
    omega
  have hi : k ≤ (betaIndices s).card := by simpa [betaIndices, Nat.card_Icc] using hs
  obtain ⟨bad, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset _ _) hbad hi
  let g : Fin k ≃ bad := (bad.equivFinOfCardEq hcard).symm
  let e (j : Fin k) := 2 * (g j : ℕ)
  have he : Function.Injective e := by
    intro a b hab
    apply g.injective
    apply Subtype.ext
    change 2 * (g a : ℕ) = 2 * (g b : ℕ) at hab
    omega
  obtain ⟨w, hwlast, hw⟩ := exists_cancellation_weights
    (fun i : Fin (k + 1) ↦ i.val + 1) e
    (fun i j hij ↦ Fin.ext (Nat.add_right_cancel hij)) (fun _ ↦ Nat.succ_pos _) he
  let good := betaIndices s \ bad
  have hrat (j : good) : ∃ a : ℚ, beta (2 * (j : ℕ)) = a := by
    apply exists_rat_of_not_irrational
    intro hj
    have hj' := Finset.mem_sdiff.mp j.property
    exact hj'.2 (hsub (Finset.mem_filter.mpr ⟨hj'.1, hj⟩))
  choose y hy using hrat
  let q (n : ℕ) : ℚ := ∑ b, (w b : ℚ) * f.q n b
  let m (j : ℕ) : ℤ := ∑ b : Fin (k + 1), w b * ((b.val + 1 : ℕ) : ℤ) ^ (2 * j)
  let a (n : ℕ) (j : good) : ℚ := (m j : ℚ) * f.rho n j
  have hm (j : ℕ) (hj : j ∈ bad) : m j = 0 := by
    obtain ⟨l, hl⟩ := g.surjective ⟨j, hj⟩
    have hl' : e l = 2 * j := congrArg (fun t : bad ↦ 2 * (t : ℕ)) hl
    simpa only [hl'] using hw l
  have hseed : q 1 ≠ 0 := by
    dsimp only [q]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun b _ ↦ by rw [f.seed_zero b, mul_zero]),
      zero_add]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hwlast) f.seed_ne
  have hq (p : ℕ) [Fact p.Prime] (hp : f.cutoff ≤ p) (hm₁ : p ≡ 1 [MOD f.modulus]) :
      ∃ u : ℚ_[p], ‖u‖ = 1 ∧
      ‖(p : ℚ_[p]) ^ f.tau * (q p : ℚ_[p]) - u * (q 1 : ℚ_[p])‖ < 1 := by
    obtain ⟨u, hu, hc⟩ := f.prime_q p hp hm₁
    refine ⟨u, hu, ?_⟩
    simp only [q, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply padic_norm_sum_lt_one
    intro b _
    have hterm : (p : ℚ_[p]) ^ f.tau * ((w b : ℚ_[p]) * (f.q p b : ℚ_[p])) -
        u * ((w b : ℚ_[p]) * (f.q 1 b : ℚ_[p])) =
        (w b : ℚ_[p]) * ((p : ℚ_[p]) ^ f.tau * (f.q p b : ℚ_[p]) - u * (f.q 1 b : ℚ_[p])) := by
      ring
    rw [hterm, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one (w b))).trans_lt (hc b)
  have ha (p : ℕ) [Fact p.Prime] (hp : f.cutoff ≤ p) (hm₁ : p ≡ 1 [MOD f.modulus]) (j : good) :
      ‖(p : ℚ_[p]) ^ f.tau * (a p j : ℚ_[p])‖ < 1 := by
    rw [show (a p j : ℚ_[p]) = (m j : ℚ_[p]) * (f.rho p j : ℚ_[p]) by
      simp only [a, Rat.cast_mul, Rat.cast_intCast], mul_left_comm, norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one (m j)))
    exact f.prime_rho p hp hm₁ _ (Finset.mem_sdiff.mp j.property).1
  have hne := frequently_nonzero_of_prime_separation (Finset.univ : Finset good) q a y
    hseed f.tau f.cutoff f.modulus f.modulus_ne hq (fun p _ hp hm₁ j _ ↦ ha p hp hm₁ j)
  have hqi (n : ℕ) (hn : Odd n) : ∃ z : ℤ, (z : ℚ) = (f.δ n : ℚ) * q n := by
    choose z hz using f.q_integral n hn
    refine ⟨∑ b, w b * z b, ?_⟩
    simp only [q, Int.cast_sum, Int.cast_mul, Finset.mul_sum, hz]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hai (n : ℕ) (hn : Odd n) (j : good) :
      ∃ z : ℤ, (z : ℚ) = (f.δ n : ℚ) * a n j := by
    obtain ⟨z, hz⟩ := f.rho_integral n hn j (Finset.mem_sdiff.mp j.property).1
    refine ⟨m j * z, ?_⟩
    push_cast
    rw [hz]
    dsimp only [a]
    ring
  let z (n : ℕ) : ℤ := if hn : Odd n then (hqi n hn).choose else 0
  let t (n : ℕ) (j : good) : ℤ := if hn : Odd n then (hai n hn j).choose else 0
  have hreal (n : ℕ) (hn : Odd n) :
      (z n : ℝ) + ∑ j : good, (t n j : ℝ) * (y j : ℝ) =
        (f.δ n : ℝ) * ((q n : ℝ) + ∑ j : good, (a n j : ℝ) * (y j : ℝ)) := by
    have hz : (z n : ℝ) = (f.δ n : ℝ) * (q n : ℝ) := by
      rw [show z n = (hqi n hn).choose by simp only [z, dite_eq_left hn]]
      exact_mod_cast (hqi n hn).choose_spec
    have ht (j : good) : (t n j : ℝ) = (f.δ n : ℝ) * (a n j : ℝ) := by
      rw [show t n j = (hai n hn j).choose by simp only [t, dite_eq_left hn]]
      exact_mod_cast (hai n hn j).choose_spec
    simp only [hz, ht, mul_add, Finset.mul_sum, mul_assoc]
  have hsum (n : ℕ) :
      (f.δ n : ℝ) * ((q n : ℝ) + ∑ j : good, (a n j : ℝ) * (y j : ℝ)) =
        ∑ b : Fin (k + 1), (w b : ℝ) * ((f.δ n : ℝ) * ((f.q n b : ℝ) +
          ∑ j ∈ betaIndices s, ((b.val + 1 : ℕ) : ℝ) ^ (2 * j) *
            (f.rho n j : ℝ) * beta (2 * j))) := by
    let F (j : ℕ) := (m j : ℝ) * (f.rho n j : ℝ) * beta (2 * j)
    have hs₁ : ∑ j : good, (a n j : ℝ) * (y j : ℝ) = ∑ j ∈ betaIndices s, F j := by
      simp only [a, Rat.cast_mul, Rat.cast_intCast, ← hy]
      change (∑ j : good, F j) = _
      rw [Finset.sum_coe_sort good F]
      apply Finset.sum_subset Finset.sdiff_subset
      intro j hj hnot
      have hj' : j ∈ bad := by simpa only [good, Finset.mem_sdiff, hj, true_and, not_not] using hnot
      simp only [F, hm j hj', Int.cast_zero, zero_mul]
    rw [hs₁]
    simp only [mul_left_comm (a := (_ : ℝ)) (b := (f.δ n : ℝ)), ← Finset.mul_sum]
    congr 1
    simp only [q, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, add_right_inj, F, m, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
  have hsmall : Tendsto (fun n ↦ (z n : ℝ) + ∑ j : good, (t n j : ℝ) * (y j : ℝ))
      oddAtTop (𝓝 0) := by
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1)))
      (fun b _ ↦ (tendsto_const_nhds (x := (w b : ℝ))).mul (f.small b))
    simp only [mul_zero, Finset.sum_const_zero] at ht
    refine ht.congr' ?_
    have ho : ∀ᶠ n in oddAtTop, Odd n := Filter.eventually_inf_principal.mpr
      (Filter.Eventually.of_forall fun _ hn ↦ hn)
    exact ho.mono (fun n hn ↦ ((hreal n hn).trans (hsum n)).symm)
  apply not_rational_approximation oddAtTop y t z hsmall
  apply frequently_oddAtTop
  refine hne.mono (fun n hn ↦ ⟨hn.1, ?_⟩)
  rw [hreal n hn.1]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (f.δ_pos n hn.1).ne')
  exact_mod_cast hn.2

end EvenBetaCounts
