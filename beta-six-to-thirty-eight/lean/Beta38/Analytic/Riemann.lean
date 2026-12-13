module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Riemann.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CoreOutline

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open MeasureTheory Set Filter Topology

theorem riemannRows : RiemannRowsStmt := by
  intro g hg
  have hC : (0 : ℝ) < Cc := by norm_num [Cc]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := huc (ε / (2 * Cc)) (by positivity)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (1 / (1000 * δ))
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have hn1 : (n0 : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
    linarith
  set h : ℝ := 1 / Mr n with hh
  have hMpos : 0 < Mr n := by unfold Mr; positivity
  have hhpos : 0 < h := by rw [hh]; positivity
  have hhδ : h < δ := by
    rw [hh, Mr, div_lt_iff₀ (by positivity)]
    have h1 : 1 / (1000 * δ) < n := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hNh : (Nn n : ℝ) * h = Cc := by
    rw [hh, Mr, Nn, Cc]; push_cast; field_simp; ring
  -- the pieces `[j h, (j+1) h] ⊆ [0, C]`
  have hsub : ∀ k : ℕ, k < Nn n → Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 Cc := by
    intro k hk x hx
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ Nn n := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) hx.1
    · calc x ≤ ((k + 1 : ℕ) : ℝ) * h := hx.2
        _ ≤ (Nn n : ℝ) * h := mul_le_mul_of_nonneg_right hk' hhpos.le
        _ = Cc := hNh
  have hint : ∀ k < Nn n, IntervalIntegrable g volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by apply mul_le_mul_of_nonneg_right _ hhpos.le; exact_mod_cast Nat.le_succ k)]
    exact hg.mono (hsub k hk)
  have hsplit : ∫ s in (0 : ℝ)..Cc, g s =
      ∑ k ∈ Finset.range (Nn n), ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h) hint]
    simp [hNh]
  have hsum : (1 / Mr n) * ∑ j ∈ Finset.range (Nn n), g (j / Mr n) =
      ∑ k ∈ Finset.range (Nn n), ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, hh]
    push_cast
    ring
  rw [Real.dist_eq, hsum, hsplit, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (Nn n), ((∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h)) -
          ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g s)|
      ≤ ∑ k ∈ Finset.range (Nn n), |(∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h)) -
          ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (Nn n), ε / (2 * Cc) * h := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk := Finset.mem_range.1 hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk)]
      have hab : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        apply mul_le_mul_of_nonneg_right _ hhpos.le; exact_mod_cast Nat.le_succ k
      have hlen : |((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h| = h := by
        push_cast; rw [show ((k : ℝ) + 1) * h - k * h = h by ring, abs_of_pos hhpos]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * h)
        (b := ((k + 1 : ℕ) : ℝ) * h) (C := ε / (2 * Cc))
        (f := fun s => g ((k : ℝ) * h) - g s) (fun x hx => ?_)
      · rw [hlen] at this
        simpa [Real.norm_eq_abs] using this
      · rw [uIoc_of_le hab] at hx
        have hxI : x ∈ Icc 0 Cc := hsub k hk ⟨hx.1.le, hx.2⟩
        have hkI : (k : ℝ) * h ∈ Icc 0 Cc := hsub k hk ⟨le_rfl, hab⟩
        have hd : dist ((k : ℝ) * h) x < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
          have : x - k * h ≤ h := by push_cast at hx; linarith [hx.2]
          linarith
        have := hδg _ hkI _ hxI hd
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]
        exact this.le
    _ = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (Nn n : ℝ) * (ε / (2 * Cc) * h) = (Nn n * h) * ε / (2 * Cc) by ring, hNh]
      field_simp
    _ < ε := by linarith

end Beta38.Analytic.CO
