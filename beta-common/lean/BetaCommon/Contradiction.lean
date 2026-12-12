module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace BetaCommon

open Filter
open scoped Topology

/-- A finite rational family has one positive integer denominator. -/
theorem exists_commonDenominator {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℝ) = (D : ℝ) * (q i : ℝ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  let a (i : ι) : ℤ := (q i).num * ((D / (q i).den : ℕ) : ℤ)
  refine ⟨D, Finset.prod_pos (fun i _ ↦ Rat.den_pos _), a, ?_⟩
  intro i
  have hi : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ i)
  have hmul : ((q i).den : ℚ) * ((D / (q i).den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hi
  have hr : (a i : ℚ) = (D : ℚ) * q i := by
    change (((q i).num * ((D / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) = _
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← hmul]
    ring
  exact_mod_cast hr

/-- Integer linear forms in finitely many rational values cannot tend to zero
while being frequently nonzero. The filter can restrict the indices to odd numbers. -/
theorem not_rational_approximation {α ι : Type*} [Fintype ι]
    (l : Filter α) (q : ι → ℚ) (a : α → ι → ℤ) (b : α → ℤ)
    (hsmall : Tendsto (fun n ↦ (b n : ℝ) + ∑ i, (a n i : ℝ) * (q i : ℝ)) l (𝓝 0))
    (hne : ∃ᶠ n in l, (b n : ℝ) + ∑ i, (a n i : ℝ) * (q i : ℝ) ≠ 0) :
    False := by
  obtain ⟨D, hD, z, hz⟩ := exists_commonDenominator q
  let form (n : α) : ℝ := (b n : ℝ) + ∑ i, (a n i : ℝ) * (q i : ℝ)
  let integral (n : α) : ℤ := (D : ℤ) * b n + ∑ i, a n i * z i
  have hcast (n : α) : (integral n : ℝ) = (D : ℝ) * form n := by
    simp only [integral, form, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_sum, hz, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlim : Tendsto (fun n ↦ (D : ℝ) * form n) l (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hsmall
  have hlt : ∀ᶠ n in l, |(D : ℝ) * form n| < 1 := by
    apply hlim.abs.eventually_lt_const
    norm_num
  obtain ⟨n, hnz, hn⟩ := (hne.and_eventually hlt).exists
  rw [← hcast] at hn
  have hi : |integral n| < 1 := by exact_mod_cast hn
  have hzero : integral n = 0 := by
    have ⟨hl, hu⟩ := abs_lt.mp hi
    omega
  have hscaled := hcast n
  rw [hzero, Int.cast_zero] at hscaled
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  exact hnz ((mul_eq_zero.mp hscaled.symm).resolve_left hD')

end BetaCommon
