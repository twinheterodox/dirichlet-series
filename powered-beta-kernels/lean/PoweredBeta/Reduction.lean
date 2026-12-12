module

public import PoweredBeta.Basic
public import BetaCommon.PrimeSeparation
public import BetaCommon.Contradiction

@[expose] public section

namespace PoweredBeta

open Filter Finset BetaCommon
open scoped Topology

/-- Linear forms indexed by the dilation factor. The multiplier can be rational.
The seed uses trimmed endpoints and need not agree with the form at dilation one. -/
structure Forms (J : Finset ℕ) where
  constant : ℕ → ℚ
  coeff : ℕ → ℕ → ℚ
  scale : ℕ → ℚ
  scale_ne : ∀ᶠ n in atTop, scale n ≠ 0
  clear_constant : ∀ n, 0 < n → ∃ z : ℤ, (z : ℚ) = scale n * constant n
  clear_coeff : ∀ n, 0 < n → ∀ j ∈ J, ∃ z : ℤ, (z : ℚ) = scale n * coeff n j
  decay : Tendsto (fun n ↦ (scale n : ℝ) * ((constant n : ℝ) +
    ∑ j ∈ J, (coeff n j : ℝ) * beta (2 * j))) atTop (𝓝 0)

/-- A nonzero residue after prime dilation forces an irrational value in the target set. -/
theorem irrational_of_forms {J : Finset ℕ} (f : Forms J)
    {seed : ℚ} (hs : seed ≠ 0) (tau P : ℕ)
    (hc : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p ≡ 1 [MOD 4] → ∃ u : ℚ_[p], ‖u‖ = 1 ∧
      ‖(p : ℚ_[p]) ^ tau * (f.constant p : ℚ_[p]) - u * (seed : ℚ_[p])‖ < 1)
    (ha : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → ∀ j ∈ J,
      ‖(p : ℚ_[p]) ^ tau * (f.coeff p j : ℚ_[p])‖ < 1) :
    ∃ j ∈ J, Irrational (beta (2 * j)) := by
  classical
  by_contra! hrat
  have hv (i : J) : ∃ y : ℚ, beta (2 * i.val) = y :=
    exists_rat_of_not_irrational (hrat _ i.property)
  choose y hy using hv
  let b (n : ℕ) : ℤ := if hn : 0 < n then (f.clear_constant n hn).choose else 0
  let a (n : ℕ) (j : J) : ℤ :=
    if hn : 0 < n then (f.clear_coeff n hn j j.property).choose else 0
  have he (n : ℕ) (hn : 0 < n) :
      (b n : ℚ) + ∑ i : J, (a n i : ℚ) * y i =
        f.scale n * (f.constant n + ∑ i : J, f.coeff n i * y i) := by
    simp only [b, a, dite_eq_left hn, (f.clear_constant n hn).choose_spec,
      fun i : J ↦ (f.clear_coeff n hn i i.property).choose_spec, mul_add, mul_sum, mul_assoc]
  apply not_rational_approximation atTop y a b
  · refine f.decay.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have he' := congrArg (fun v : ℚ ↦ (v : ℝ)) (he n hn).symm
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_sum, Rat.cast_intCast] at he'
    rw [← sum_coe_sort J (fun j ↦ (f.coeff n j : ℝ) * beta (2*j))]
    simpa only [← hy] using he'
  let c (n : ℕ) := if n = 1 then seed else f.constant n
  have hsep := frequently_nonzero_of_prime_separation (univ : Finset J) c
    (fun n j ↦ f.coeff n j) y (by simpa [c] using hs) tau P 4 (by decide)
    (fun p hp hP hm ↦ by
      have hn : p ≠ 1 := hp.out.ne_one
      simpa only [c, ite_eq_right hn, ite_true] using hc p hP hm)
    (fun p _ hP _ i _ ↦ ha p hP i i.property)
  refine (hsep.and_eventually (f.scale_ne.and (eventually_gt_atTop 1))).mono ?_
  rintro n ⟨⟨_, hne⟩, hδ, hn⟩
  simp only [c, ite_eq_right (ne_of_gt hn)] at hne
  have hz : (b n : ℚ) + ∑ i : J, (a n i : ℚ) * y i ≠ 0 := by
    rw [he n (by omega)]
    exact mul_ne_zero hδ hne
  exact_mod_cast hz

end PoweredBeta
