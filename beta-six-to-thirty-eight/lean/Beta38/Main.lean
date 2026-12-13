module

/- Adapted from beta-4-22-irrationality, Beta22/Main.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Interfaces

@[expose] public section

noncomputable section

namespace Beta38

open Filter Topology

theorem oneOfBeta6To38_of_props (A P : ℝ) (hAP : A < P)
    (hrank : RankProp) (hana : AnalyticProp A) (hari : ArithProp P) : OneOfBeta6To38 := by
  by_contra hcon
  have hrat : ∀ j ∈ Finset.Icc 3 19, ∃ q : ℚ, BetaIrr.dirichletBeta (2 * j) = q := by
    intro j hj
    by_contra hq
    apply hcon
    refine ⟨j, hj, ?_⟩
    rintro ⟨q, hq'⟩
    exact hq ⟨q, hq'.symm⟩
  obtain ⟨E, hE, hup⟩ := hana
  have hsmall : ∀ᶠ n : ℕ in atTop, E n / (n : ℝ) ^ 2 < (P - A) * 10 ^ 6 :=
    hE.eventually (eventually_lt_nhds (by nlinarith))
  obtain ⟨n, hn1, hs, hlow⟩ :=
    ((eventually_ge_atTop 1).and (hsmall.and (hari hrat))).exists
  obtain ⟨rows, cols, hne⟩ := hrank n hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hEn : E n < (P - A) * 10 ^ 6 * (n : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hsq).mp hs
    linarith
  have hu := hup n hn1 rows cols
  have hl := hlow rows cols hne
  have hpos : 0 < |((Hmat n).submatrix rows cols).det| := abs_pos.mpr hne
  have hlog := (Real.log_le_iff_le_exp hpos).mpr hu
  nlinarith

end Beta38
