module

public import Ordinary.Data
public import Mathlib.Analysis.PSeries

@[expose] public noncomputable section
namespace Ordinary
open Complex Finset Filter

theorem poly_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (j k : ℕ) :
    ‖z^j / (j:ℂ)^k‖ ≤ 1/(j:ℝ)^k := by
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)

theorem series_sum {z : ℂ} (hz : ‖z‖ ≤ 1) {k : ℕ} (hk : 1 < k) :
    Summable (fun j : ℕ => z^j / (j:ℂ)^k) :=
  .of_norm_bounded (Real.summable_one_div_nat_pow.mpr hk) (fun j => poly_bound hz j k)

theorem poly_cont (n : ℕ) :
    ContinuousOn (polylog (n+1)) {z : ℂ | ‖z‖ ≤ 1} := by
  change ContinuousOn (fun z : ℂ => ∑' j : ℕ, z^j/(j:ℂ)^(n+2)) _
  exact continuousOn_tsum (fun j => by fun_prop)
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n+2))
    (fun j z hz => poly_bound hz j _)

theorem poly_series {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    HasSum (fun j : ℕ => z^j / (j:ℂ)^(n+1)) (polylog n z) := by
  cases n with
  | zero => simpa [polylog] using Complex.hasSum_taylorSeries_neg_log hz
  | succ n => exact (series_sum hz.le (by omega : 1 < n+2)).hasSum

theorem poly_deriv {z : ℂ} (hz : ‖z‖ < 1) (hne : z ≠ 0) (n : ℕ) :
    HasDerivAt (polylog (n+1)) (polylog n z / z) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have hu : Summable (fun j : ℕ => r^(j-1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_geometric_of_lt_one hr0.le hr'
  let f := fun (j : ℕ) (x : ℂ) => x^j/(j:ℂ)^(n+2)
  let g := fun (j : ℕ) (x : ℂ) => x^(j-1)/(j:ℂ)^(n+1)
  have hg (j : ℕ) (x : ℂ) (_ : x ∈ Metric.ball (0:ℂ) r) :
      HasDerivAt (f j) (g j x) x := by
    unfold f g
    convert (hasDerivAt_pow j x).div_const ((j:ℂ)^(n+2)) using 1
    by_cases hj : j = 0
    · simp [hj]
    rw [pow_succ _ (n+1)]
    field_simp
  have hbound (j : ℕ) (x : ℂ) (hx : x ∈ Metric.ball (0:ℂ) r) :
      ‖g j x‖ ≤ r^(j-1) := by
    simp only [Metric.mem_ball,dist_zero_right] at hx
    by_cases hj : j = 0
    · simp [g,hj]
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    simp only [g,norm_div,norm_pow,Complex.norm_natCast]
    exact (div_le_self (by positivity) (one_le_pow₀ hj')).trans
      (pow_le_pow_left₀ (norm_nonneg x) hx.le _)
  have hmem : z ∈ Metric.ball (0:ℂ) r := by simpa
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected hg hbound hmem (series_sum hz.le (by omega)) hmem
  have hsum : HasSum (fun j => g j z) (polylog n z / z) := by
    apply ((poly_series hz n).div_const z).congr_fun
    intro j
    cases j with
    | zero => simp [g]
    | succ j => simp only [g,Nat.add_sub_cancel,pow_succ z];field_simp
  rw [hsum.tsum_eq] at hd
  exact hd

end Ordinary
