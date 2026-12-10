module

public import EvenBeta.AnalyticTaylor
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! The one-sided Abel step for termwise Taylor coefficients. An
absolutely majorized derivative series, evaluated at an endpoint,
gives the same derivative as its analytic continuation. -/

namespace EvenBeta

open Set Filter
open scoped Topology

theorem iteratedDeriv_eq_tsum_at_closure {ι : Type*}
    {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℝ} {f : ι → ℝ → ℝ} (k : ℕ)
    (hg : AnalyticOnNhd ℝ g (closure s))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (closure s))
    (he : EqOn g (fun z ↦ ∑' i, f i z) s)
    (hu : ∀ j ≤ k, ∃ u : ι → ℝ, Summable u ∧
      ∀ i z, z ∈ closure s → ‖iteratedDeriv j (f i) z‖ ≤ u i)
    {x : ℝ} (hx : x ∈ closure s) :
    iteratedDeriv k g x = ∑' i, iteratedDeriv k (f i) x := by
  have hsum (j : ℕ) (hj : j ≤ k) : SummableLocallyUniformlyOn (fun i ↦
      iteratedDerivWithin j (f i) s) s := by
    apply SummableLocallyUniformlyOn_of_locally_bounded hs
    intro K hK _
    obtain ⟨u, hu, hb⟩ := hu j hj
    refine ⟨u, hu, fun i z hz ↦ ?_⟩
    rw [iteratedDerivWithin_of_isOpen hs (hK hz)]
    exact hb i z (subset_closure (hK hz))
  have hd : EqOn (iteratedDeriv k g) (fun z ↦ ∑' i, iteratedDeriv k (f i) z) s := by
    intro z hz
    rw [← iteratedDerivWithin_of_isOpen hs hz, iteratedDerivWithin_congr he hz,
      iteratedDerivWithin_tsum k hs hz]
    · exact tsum_congr fun i ↦ iteratedDerivWithin_of_isOpen hs hz
    · intro y hy
      simpa using (hsum 0 (Nat.zero_le k)).summable hy
    · exact fun j _ hj ↦ hsum j hj
    · intro i j y _ hj
      have heq : iteratedDerivWithin j (f i) s =ᶠ[𝓝 y] iteratedDeriv j (f i) := by
        filter_upwards [hs.mem_nhds hj] with w hw
        exact iteratedDerivWithin_of_isOpen hs hw
      exact ((hf i y (subset_closure hj)).iterated_deriv j).differentiableAt.congr_of_eventuallyEq
        (by simpa only [iteratedDeriv_eq_iterate] using heq)
  apply hd.of_subset_closure _ _ subset_closure (fun _ h ↦ h) hx
  · intro z hz
    simpa only [iteratedDeriv_eq_iterate] using
      ((hg z hz).iterated_deriv k).continuousAt.continuousWithinAt (s := closure s)
  · obtain ⟨u, hu, hb⟩ := hu k le_rfl
    have hsum' := HasSumUniformlyOn.of_norm_le_summable hu hb
    apply (hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hsum').continuousOn
    apply Filter.Eventually.frequently
    filter_upwards with F
    classical
    induction F using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (closure s))
    | insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      have he' : ContinuousOn (iteratedDeriv k (f i)) (closure s) := by
        intro z hz
        simpa only [iteratedDeriv_eq_iterate] using
          ((hf i z hz).iterated_deriv k).continuousAt.continuousWithinAt (s := closure s)
      exact he'.add ih

theorem normalized_iteratedDeriv_eq_tsum_at_closure {ι : Type*}
    {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℝ} {f : ι → ℝ → ℝ} (k : ℕ)
    (hg : AnalyticOnNhd ℝ g (closure s))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (closure s))
    (he : EqOn g (fun z ↦ ∑' i, f i z) s)
    (hu : ∀ j ≤ k, ∃ u : ι → ℝ, Summable u ∧
      ∀ i z, z ∈ closure s → ‖iteratedDeriv j (f i) z‖ ≤ u i)
    {x : ℝ} (hx : x ∈ closure s) :
    PowerSeries.coeff k (analyticTaylor x g) =
      ∑' i, PowerSeries.coeff k (analyticTaylor x (f i)) := by
  simp only [coeff_analyticTaylor]
  rw [iteratedDeriv_eq_tsum_at_closure hs k hg hf he hu hx, tsum_div_const]

/-- The binomial bound used for the normalized monomial derivatives. -/
theorem choose_le_exp_pow (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 / (k : ℝ) * n) ^ k := by
  by_cases h : k ≤ n
  · refine (Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range_succ_iff.mpr le_rfl)).trans ?_
    exact Real.sum_choose_le_exp_pow h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

end EvenBeta
