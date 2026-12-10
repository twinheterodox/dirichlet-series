module

public import EvenBeta.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Fischler's weak-rank criterion over the rationals, specialized to a
distinguished target value 1. The proof uses simultaneous approximation of
the other basis values. -/

namespace EvenBeta

open Filter
open scoped Topology

private theorem tendsto_exp_neg_rate {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ ↦ Real.exp (a * n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos a).le (by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact ha)
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change Real.exp a ^ n = Real.exp (a * (n : ℝ))
  rw [mul_comm a, Real.exp_nat_mul]

/-- The dimension estimate for integer linear forms on a finite vector.
The filter allows the construction to use any unbounded set of indices.
`u = log B` and `v = log α` are the two logarithmic rates. -/
theorem weak_rank_dimension {ι : Type*} [Fintype ι] {rows : ℕ → Type*}
    (θ : ι → ℝ) (zero : ι) (hzero : θ zero = 1) (L : ∀ n, rows n → ι → ℤ)
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    {u v : ℝ} (hu : 0 < u) (_hv : v < 0)
    (coeff : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i j,
      |(L n i j : ℝ)| ≤ Real.exp ((u + ε) * n))
    (value : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i,
      |∑ j, (L n i j : ℝ) * θ j| ≤ Real.exp ((v + ε) * n))
    (rank : ∀ᶠ n in l, ∀ z : ι → ℚ, (∀ i, ∑ j, (L n i j : ℚ) * z j = 0) → z zero = 0) :
    1 - v / u ≤ (Module.finrank ℚ (valueSpan θ) : ℝ) := by
  classical
  by_contra! hdim
  obtain ⟨d, hd, ⟨coords⟩⟩ := exists_integerCoordinates θ zero hzero
  have hd' : (Module.finrank ℚ (valueSpan θ) : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hd.symm
  rw [hd'] at hdim
  have hdu : (d : ℝ) * u + v < 0 := by
    have hdlt : (d : ℝ) < -v / u := by rw [neg_div]; linarith
    have hh := (lt_div_iff₀ hu).1 hdlt
    linarith
  let ε := -((d : ℝ) * u + v) / (2 * (2 * (d : ℝ) + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hdu) (by positivity)
  let approximationRate := u + 2 * ε
  have happroximationRate : 0 < approximationRate := by dsimp [approximationRate]; linarith
  have hcoeffrate : u + ε - approximationRate < 0 := by dsimp [approximationRate]; linarith
  have hvaluerate : (d : ℝ) * approximationRate + (v + ε) < 0 := by
    have he : ε * (2 * (d : ℝ) + 1) = -((d : ℝ) * u + v) / 2 := by
      dsimp [ε]
      have hn : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    dsimp [approximationRate]
    nlinarith only [hdu, he]
  let C : ℝ := ∑ j : ι, ∑ k : Fin d, |(coords.coeff j k : ℝ)|
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let scale : ℝ := (2 : ℝ) ^ d * (coords.denominator : ℝ)
  have hlimit : Tendsto (fun n : ℕ ↦
      scale * Real.exp (((d : ℝ) * approximationRate + (v + ε)) * n) +
        C * Real.exp ((u + ε - approximationRate) * n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_exp_neg_rate hvaluerate).const_mul scale).add
        ((tendsto_exp_neg_rate hcoeffrate).const_mul C)
  have heventually : ∀ᶠ n : ℕ in l,
      scale * Real.exp (((d : ℝ) * approximationRate + (v + ε)) * n) +
        C * Real.exp ((u + ε - approximationRate) * n) < 1 :=
    (hlimit.eventually_lt_const zero_lt_one).filter_mono hl
  have good : ∀ᶠ n in l,
      (∀ i j, |(L n i j : ℝ)| ≤ Real.exp ((u + ε) * n)) ∧
      (∀ i, |∑ j, (L n i j : ℝ) * θ j| ≤ Real.exp ((v + ε) * n)) ∧
      (∀ z : ι → ℚ, (∀ i, ∑ j, (L n i j : ℚ) * z j = 0) → z zero = 0) ∧
      scale * Real.exp (((d : ℝ) * approximationRate + (v + ε)) * n) +
        C * Real.exp ((u + ε - approximationRate) * n) < 1 := by
    exact (coeff ε hε).and ((value ε hε).and (rank.and heventually))
  obtain ⟨n, hc, hval, hRank, hn⟩ := good.exists
  let x := Real.exp (approximationRate * n)
  let Q : ℕ := ⌈x⌉₊
  have hx : 0 < x := Real.exp_pos _
  have hx1 : 1 ≤ x := Real.one_le_exp_iff.mpr (mul_nonneg happroximationRate.le (by positivity))
  have hQlo : x ≤ (Q : ℝ) := Nat.le_ceil _
  have hQhi : (Q : ℝ) ≤ 2 * x := by
    have hh := Nat.ceil_lt_add_one hx.le
    change (Q : ℝ) < x + 1 at hh
    linarith
  have hQ : 0 < Q := by exact_mod_cast hx.trans_le hQlo
  apply integer_forms_contradiction coords (L n) hRank hQ
  intro i
  have hmain : (Q : ℝ) ^ d * (coords.denominator : ℝ) * |∑ j, (L n i j : ℝ) * θ j| ≤
      scale * Real.exp (((d : ℝ) * approximationRate + (v + ε)) * n) := by
    calc
      _ ≤ (2 * x) ^ d * (coords.denominator : ℝ) * Real.exp ((v + ε) * n) := by
        gcongr
        exact hval i
      _ = _ := by
        dsimp [x, scale]
        rw [mul_pow]
        have he : Real.exp (approximationRate * n) ^ d * Real.exp ((v + ε) * n) =
            Real.exp (((d : ℝ) * approximationRate + (v + ε)) * n) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring
  have herr : (∑ j, |(L n i j : ℝ)| * ∑ k, |(coords.coeff j k : ℝ)|) / (Q : ℝ) ≤
      C * Real.exp ((u + ε - approximationRate) * n) := by
    have hsum : (∑ j, |(L n i j : ℝ)| * ∑ k, |(coords.coeff j k : ℝ)|) ≤
        Real.exp ((u + ε) * n) * C := by
      dsimp [C]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hc i j) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc
      _ ≤ (Real.exp ((u + ε) * n) * C) / (Q : ℝ) :=
        div_le_div_of_nonneg_right hsum (hx.le.trans hQlo)
      _ ≤ (Real.exp ((u + ε) * n) * C) / x :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hC) hx hQlo
      _ = _ := by
        dsimp [x]
        rw [mul_comm (Real.exp _), mul_div_assoc, ← Real.exp_sub]
        congr 2
        ring
  simpa using (add_le_add hmain herr).trans_lt hn

end EvenBeta
