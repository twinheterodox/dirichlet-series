module

/- Adapted from telaviv/beta-irrationality v1.0 (Apache-2.0).
   Rational enclosures for the fifteen-value phase at x = 151467/200000. -/
public import FifteenBeta.Size.Phi

@[expose] public section

namespace BetaIrr.Fifteen.Size

open Real
open BetaIrr.Size (F log_series_bounds log_decomp)


lemma logc0 : (-4915097867788763 / 1000000000000000 : ℝ) ≤ Real.log (1467 / 200000 : ℝ) ∧ Real.log (1467 / 200000 : ℝ) ≤ (-2457548933494381 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (39609 / 40000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1467 / 200000 : ℝ) (39609 / 40000 : ℝ) 0 0 0 3 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc1 : (-277949587401089 / 1000000000000000 : ℝ) ≤ Real.log (151467 / 200000 : ℝ) ∧ Real.log (151467 / 200000 : ℝ) ≤ (-4342962293767 / 15625000000000 : ℝ) := by
  have hz := log_series_bounds (50489 / 50000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (151467 / 200000 : ℝ) (50489 / 50000 : ℝ) 0 2 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc2 : (-264288949635669 / 1000000000000000 : ℝ) ≤ Real.log (460651 / 600000 : ℝ) ∧ Real.log (460651 / 600000 : ℝ) ≤ (-66072237008917 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (12437577 / 12500000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (460651 / 600000 : ℝ) (12437577 / 12500000 : ℝ) 0 1 0 4 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc3 : (-50162482430489 / 200000000000000 : ℝ) ≤ Real.log (466901 / 600000 : ℝ) ∧ Real.log (466901 / 600000 : ℝ) ≤ (-62703102688111 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (466901 / 468750 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (466901 / 600000 : ℝ) (466901 / 468750 : ℝ) 0 5 0 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc4 : (-237515079069797 / 1000000000000000 : ℝ) ≤ Real.log (157717 / 200000 : ℝ) ∧ Real.log (157717 / 200000 : ℝ) ≤ (-59378769617449 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (157717 / 160000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (157717 / 200000 : ℝ) (157717 / 160000 : ℝ) 2 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc5 : (-224392247577601 / 1000000000000000 : ℝ) ≤ Real.log (479401 / 600000 : ℝ) ∧ Real.log (479401 / 600000 : ℝ) ≤ (-140245154361 / 625000000000 : ℝ) := by
  have hz := log_series_bounds (479401 / 480000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (479401 / 600000 : ℝ) (479401 / 480000 : ℝ) 2 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc6 : (-13214962285887 / 62500000000000 : ℝ) ≤ Real.log (485651 / 600000 : ℝ) ∧ Real.log (485651 / 600000 : ℝ) ≤ (-211439395974191 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (485651 / 480000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (485651 / 600000 : ℝ) (485651 / 480000 : ℝ) 2 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc7 : (-49663044815803 / 250000000000000 : ℝ) ≤ Real.log (163967 / 200000 : ℝ) ∧ Real.log (163967 / 200000 : ℝ) ≤ (-198652177663211 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (163967 / 162000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (163967 / 200000 : ℝ) (163967 / 162000 : ℝ) 0 2 4 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc8 : (-93013205801797 / 500000000000000 : ℝ) ≤ Real.log (498151 / 600000 : ℝ) ∧ Real.log (498151 / 600000 : ℝ) ≤ (-186026411003593 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (498151 / 500000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (498151 / 600000 : ℝ) (498151 / 500000 : ℝ) 0 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc9 : (-86779034438799 / 500000000000000 : ℝ) ≤ Real.log (504401 / 600000 : ℝ) ∧ Real.log (504401 / 600000 : ℝ) ≤ (-173558068277597 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (504401 / 500000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (504401 / 600000 : ℝ) (504401 / 500000 : ℝ) 0 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc10 : (-6449730947551 / 40000000000000 : ℝ) ≤ Real.log (170217 / 200000 : ℝ) ∧ Real.log (170217 / 200000 : ℝ) ≤ (-80621636044387 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (18913 / 18750 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (170217 / 200000 : ℝ) (18913 / 18750 : ℝ) 0 5 3 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc11 : (-74539144596149 / 500000000000000 : ℝ) ≤ Real.log (516901 / 600000 : ℝ) ∧ Real.log (516901 / 600000 : ℝ) ≤ (-149078287592297 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (516901 / 518400 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (516901 / 600000 : ℝ) (516901 / 518400 : ℝ) 2 0 3 0 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc12 : (-137059514679709 / 1000000000000000 : ℝ) ≤ Real.log (523151 / 600000 : ℝ) ∧ Real.log (523151 / 600000 : ℝ) ≤ (-34264878269927 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (523151 / 518400 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (523151 / 600000 : ℝ) (523151 / 518400 : ℝ) 2 0 3 0 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc13 : (-62591738502239 / 500000000000000 : ℝ) ≤ Real.log (176467 / 200000 : ℝ) ∧ Real.log (176467 / 200000 : ℝ) ≤ (-125183476004477 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (1588203 / 1600000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (176467 / 200000 : ℝ) (1588203 / 1600000 : ℝ) 3 0 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc14 : (-113446826008537 / 1000000000000000 : ℝ) ≤ Real.log (535651 / 600000 : ℝ) ∧ Real.log (535651 / 600000 : ℝ) ≤ (-14180853151067 / 125000000000000 : ℝ) := by
  have hz := log_series_bounds (535651 / 540000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (535651 / 600000 : ℝ) (535651 / 540000 : ℝ) 0 1 2 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc15 : (-101846327676767 / 1000000000000000 : ℝ) ≤ Real.log (541901 / 600000 : ℝ) ∧ Real.log (541901 / 600000 : ℝ) ≤ (-50923163438383 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (541901 / 540000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (541901 / 600000 : ℝ) (541901 / 540000 : ℝ) 0 1 2 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc16 : (-90378859169009 / 1000000000000000 : ℝ) ≤ Real.log (182717 / 200000 : ℝ) ∧ Real.log (182717 / 200000 : ℝ) ≤ (-5648678648063 / 62500000000000 : ℝ) := by
  have hz := log_series_bounds (182717 / 180000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (182717 / 200000 : ℝ) (182717 / 180000 : ℝ) 0 1 2 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc17 : (-19760351026037 / 250000000000000 : ℝ) ≤ Real.log (554401 / 600000 : ℝ) ∧ Real.log (554401 / 600000 : ℝ) ≤ (-79041403104147 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (4989609 / 5000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (554401 / 600000 : ℝ) (4989609 / 5000000 : ℝ) 0 0 0 3 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc18 : (-13566209436147 / 200000000000000 : ℝ) ≤ Real.log (560651 / 600000 : ℝ) ∧ Real.log (560651 / 600000 : ℝ) ≤ (-33915523090367 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (5045859 / 5000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (560651 / 600000 : ℝ) (5045859 / 5000000 : ℝ) 0 0 0 3 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc19 : (-56744970501273 / 1000000000000000 : ℝ) ≤ Real.log (188967 / 200000 : ℝ) ∧ Real.log (188967 / 200000 : ℝ) ≤ (-7093121162659 / 125000000000000 : ℝ) := by
  have hz := log_series_bounds (62989 / 62500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (188967 / 200000 : ℝ) (62989 / 62500 : ℝ) 0 4 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc20 : (-45780448509233 / 1000000000000000 : ℝ) ≤ Real.log (573151 / 600000 : ℝ) ∧ Real.log (573151 / 600000 : ℝ) ≤ (-2861277956827 / 62500000000000 : ℝ) := by
  have hz := log_series_bounds (573151 / 576000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (573151 / 600000 : ℝ) (573151 / 576000 : ℝ) 3 0 1 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc21 : (-34934844555559 / 1000000000000000 : ℝ) ≤ Real.log (579401 / 600000 : ℝ) ∧ Real.log (579401 / 600000 : ℝ) ≤ (-17467421677779 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (579401 / 576000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (579401 / 600000 : ℝ) (579401 / 576000 : ℝ) 3 0 1 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc22 : (-968224282931 / 40000000000000 : ℝ) ≤ Real.log (195217 / 200000 : ℝ) ∧ Real.log (195217 / 200000 : ℝ) ≤ (-12102802636637 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (195217 / 194400 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (195217 / 200000 : ℝ) (195217 / 194400 : ℝ) 0 1 5 0 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc23 : (-13590264046321 / 1000000000000000 : ℝ) ≤ Real.log (591901 / 600000 : ℝ) ∧ Real.log (591901 / 600000 : ℝ) ≤ (-169878300579 / 12500000000000 : ℝ) := by
  have hz := log_series_bounds (591901 / 600000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (591901 / 600000 : ℝ) (591901 / 600000 : ℝ) 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc24 : (-1543212389591 / 500000000000000 : ℝ) ≤ Real.log (598151 / 600000 : ℝ) ∧ Real.log (598151 / 600000 : ℝ) ≤ (-3086424779181 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (598151 / 600000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (598151 / 600000 : ℝ) (598151 / 600000 : ℝ) 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc25 : (730822971449 / 100000000000000 : ℝ) ≤ Real.log (201467 / 200000 : ℝ) ∧ Real.log (201467 / 200000 : ℝ) ≤ (7308229714491 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (201467 / 200000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (201467 / 200000 : ℝ) (201467 / 200000 : ℝ) 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc26 : (3519189023879 / 200000000000000 : ℝ) ≤ Real.log (610651 / 600000 : ℝ) ∧ Real.log (610651 / 600000 : ℝ) ≤ (4398986729849 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (610651 / 607500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (610651 / 600000 : ℝ) (610651 / 607500 : ℝ) 0 4 4 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc27 : (27778901402941 / 1000000000000000 : ℝ) ≤ Real.log (616901 / 600000 : ℝ) ∧ Real.log (616901 / 600000 : ℝ) ≤ (13889451301471 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (616901 / 625000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (616901 / 600000 : ℝ) (616901 / 625000 : ℝ) 0 3 0 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc28 : (18929604600777 / 500000000000000 : ℝ) ≤ Real.log (207717 / 200000 : ℝ) ∧ Real.log (207717 / 200000 : ℝ) ≤ (7571842080311 / 200000000000000 : ℝ) := by
  have hz := log_series_bounds (623151 / 625000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (207717 / 200000 : ℝ) (623151 / 625000 : ℝ) 0 3 0 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc29 : (5979864703023 / 125000000000000 : ℝ) ≤ Real.log (629401 / 600000 : ℝ) ∧ Real.log (629401 / 600000 : ℝ) ≤ (9567783764837 / 200000000000000 : ℝ) := by
  have hz := log_series_bounds (629401 / 625000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (629401 / 600000 : ℝ) (629401 / 625000 : ℝ) 0 3 0 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc30 : (14430003691227 / 250000000000000 : ℝ) ≤ Real.log (635651 / 600000 : ℝ) ∧ Real.log (635651 / 600000 : ℝ) ≤ (57720015964909 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (635651 / 640000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (635651 / 600000 : ℝ) (635651 / 640000 : ℝ) 4 0 0 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc31 : (33752215244651 / 500000000000000 : ℝ) ≤ Real.log (213967 / 200000 : ℝ) ∧ Real.log (213967 / 200000 : ℝ) ≤ (67504431489303 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (213967 / 216000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (213967 / 200000 : ℝ) (213967 / 216000 : ℝ) 0 0 3 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc32 : (11499847737529 / 31250000000000 : ℝ) ≤ Real.log (288967 / 200000 : ℝ) ∧ Real.log (288967 / 200000 : ℝ) ≤ (367995128800929 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (288967 / 288000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (288967 / 200000 : ℝ) (288967 / 288000 : ℝ) 2 0 2 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc33 : (468973564819 / 1250000000000 : ℝ) ≤ Real.log (873151 / 600000 : ℝ) ∧ Real.log (873151 / 600000 : ℝ) ≤ (375178853055201 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (873151 / 864000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (873151 / 600000 : ℝ) (873151 / 864000 : ℝ) 2 0 2 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc34 : (38231133795247 / 100000000000000 : ℝ) ≤ Real.log (879401 / 600000 : ℝ) ∧ Real.log (879401 / 600000 : ℝ) ≤ (382311339352471 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (7914609 / 8000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (879401 / 600000 : ℝ) (7914609 / 8000000 : ℝ) 3 0 0 3 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc35 : (389393311879627 / 1000000000000000 : ℝ) ≤ Real.log (295217 / 200000 : ℝ) ∧ Real.log (295217 / 200000 : ℝ) ≤ (97348328319907 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (7970859 / 8000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (295217 / 200000 : ℝ) (7970859 / 8000000 : ℝ) 3 0 0 3 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc36 : (49553185557677 / 125000000000000 : ℝ) ≤ Real.log (891901 / 600000 : ℝ) ∧ Real.log (891901 / 600000 : ℝ) ≤ (396425484861417 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (891901 / 900000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (891901 / 600000 : ℝ) (891901 / 900000 : ℝ) 0 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc37 : (80681710040389 / 200000000000000 : ℝ) ≤ Real.log (898151 / 600000 : ℝ) ∧ Real.log (898151 / 600000 : ℝ) ≤ (201704275300973 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (898151 / 900000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (898151 / 600000 : ℝ) (898151 / 900000 : ℝ) 0 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc38 : (205171595348299 / 500000000000000 : ℝ) ≤ Real.log (301467 / 200000 : ℝ) ∧ Real.log (301467 / 200000 : ℝ) ≤ (410343191096599 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (100489 / 100000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (301467 / 200000 : ℝ) (100489 / 100000 : ℝ) 0 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc39 : (208615036474317 / 500000000000000 : ℝ) ≤ Real.log (910651 / 600000 : ℝ) ∧ Real.log (910651 / 600000 : ℝ) ≤ (83446014669727 / 200000000000000 : ℝ) := by
  have hz := log_series_bounds (910651 / 900000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (910651 / 600000 : ℝ) (910651 / 900000 : ℝ) 0 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc40 : (424069849750727 / 1000000000000000 : ℝ) ≤ Real.log (916901 / 600000 : ℝ) ∧ Real.log (916901 / 600000 : ℝ) ≤ (53008731393841 / 125000000000000 : ℝ) := by
  have hz := log_series_bounds (24756327 / 25000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (916901 / 600000 : ℝ) (24756327 / 25000000 : ℝ) 0 0 0 4 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc41 : (107715790538183 / 250000000000000 : ℝ) ≤ Real.log (307717 / 200000 : ℝ) ∧ Real.log (307717 / 200000 : ℝ) ≤ (430863163552733 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (24925077 / 25000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (307717 / 200000 : ℝ) (24925077 / 25000000 : ℝ) 0 0 0 4 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc42 : (218805318398891 / 500000000000000 : ℝ) ≤ Real.log (929401 / 600000 : ℝ) ∧ Real.log (929401 / 600000 : ℝ) ≤ (437610637997783 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (929401 / 937500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (929401 / 600000 : ℝ) (929401 / 937500 : ℝ) 0 4 0 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc43 : (5553911098543 / 12500000000000 : ℝ) ≤ Real.log (935651 / 600000 : ℝ) ∧ Real.log (935651 / 600000 : ℝ) ≤ (444312889083441 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (935651 / 937500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (935651 / 600000 : ℝ) (935651 / 937500 : ℝ) 0 4 0 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc44 : (90194103539307 / 200000000000000 : ℝ) ≤ Real.log (313967 / 200000 : ℝ) ∧ Real.log (313967 / 200000 : ℝ) ≤ (56371314862067 / 125000000000000 : ℝ) := by
  have hz := log_series_bounds (313967 / 312500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (313967 / 200000 : ℝ) (313967 / 312500 : ℝ) 0 4 0 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc45 : (228792058326311 / 500000000000000 : ℝ) ≤ Real.log (948151 / 600000 : ℝ) ∧ Real.log (948151 / 600000 : ℝ) ≤ (457584117452623 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (948151 / 960000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (948151 / 600000 : ℝ) (948151 / 960000 : ℝ) 3 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc46 : (464154262943187 / 1000000000000000 : ℝ) ≤ Real.log (954401 / 600000 : ℝ) ∧ Real.log (954401 / 600000 : ℝ) ≤ (116038565935797 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (954401 / 960000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (954401 / 600000 : ℝ) (954401 / 960000 : ℝ) 3 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc47 : (235340762010169 / 500000000000000 : ℝ) ≤ Real.log (320217 / 200000 : ℝ) ∧ Real.log (320217 / 200000 : ℝ) ≤ (470681524820339 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (320217 / 320000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (320217 / 200000 : ℝ) (320217 / 320000 : ℝ) 3 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc48 : (119291614025851 / 250000000000000 : ℝ) ≤ Real.log (966901 / 600000 : ℝ) ∧ Real.log (966901 / 600000 : ℝ) ≤ (95433291380681 / 200000000000000 : ℝ) := by
  have hz := log_series_bounds (966901 / 960000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (966901 / 600000 : ℝ) (966901 / 960000 : ℝ) 3 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc49 : (48360960466019 / 100000000000000 : ℝ) ≤ Real.log (973151 / 600000 : ℝ) ∧ Real.log (973151 / 600000 : ℝ) ≤ (483609605460191 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (973151 / 960000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (973151 / 600000 : ℝ) (973151 / 960000 : ℝ) 3 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc50 : (61251438050351 / 125000000000000 : ℝ) ≤ Real.log (326467 / 200000 : ℝ) ∧ Real.log (326467 / 200000 : ℝ) ≤ (490011505802809 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (326467 / 324000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (326467 / 200000 : ℝ) (326467 / 324000 : ℝ) 0 1 4 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc51 : (99274536229651 / 200000000000000 : ℝ) ≤ Real.log (985651 / 600000 : ℝ) ∧ Real.log (985651 / 600000 : ℝ) ≤ (15511646298383 / 31250000000000 : ℝ) := by
  have hz := log_series_bounds (985651 / 1000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (985651 / 600000 : ℝ) (985651 / 1000000 : ℝ) 0 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc52 : (62836706061931 / 125000000000000 : ℝ) ≤ Real.log (991901 / 600000 : ℝ) ∧ Real.log (991901 / 600000 : ℝ) ≤ (502693648895449 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (991901 / 1000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (991901 / 600000 : ℝ) (991901 / 1000000 : ℝ) 0 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc53 : (127243728012363 / 250000000000000 : ℝ) ≤ Real.log (332717 / 200000 : ℝ) ∧ Real.log (332717 / 200000 : ℝ) ≤ (508974912449453 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (998151 / 1000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (332717 / 200000 : ℝ) (998151 / 1000000 : ℝ) 0 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc54 : (64402120935009 / 125000000000000 : ℝ) ≤ Real.log (1004401 / 600000 : ℝ) ∧ Real.log (1004401 / 600000 : ℝ) ≤ (515216967880073 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (1004401 / 1000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1004401 / 600000 : ℝ) (1004401 / 1000000 : ℝ) 0 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc55 : (521420301232607 / 1000000000000000 : ℝ) ≤ Real.log (1010651 / 600000 : ℝ) ∧ Real.log (1010651 / 600000 : ℝ) ≤ (16294384426019 / 31250000000000 : ℝ) := by
  have hz := log_series_bounds (1010651 / 1000000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1010651 / 600000 : ℝ) (1010651 / 1000000 : ℝ) 0 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc56 : (412176086153 / 781250000000 : ℝ) ≤ Real.log (338967 / 200000 : ℝ) ∧ Real.log (338967 / 200000 : ℝ) ≤ (527585391675841 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (37663 / 37500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (338967 / 200000 : ℝ) (37663 / 37500 : ℝ) 0 4 3 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc57 : (21348508169621 / 40000000000000 : ℝ) ≤ Real.log (1023151 / 600000 : ℝ) ∧ Real.log (1023151 / 600000 : ℝ) ≤ (266856352820263 / 500000000000000 : ℝ) := by
  have hz := log_series_bounds (1023151 / 1012500 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1023151 / 600000 : ℝ) (1023151 / 1012500 : ℝ) 0 4 3 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc58 : (26990135131613 / 50000000000000 : ℝ) ≤ Real.log (1029401 / 600000 : ℝ) ∧ Real.log (1029401 / 600000 : ℝ) ≤ (539802704232261 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (3088203 / 3125000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1029401 / 600000 : ℝ) (3088203 / 3125000 : ℝ) 0 3 0 2 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc59 : (136463959363161 / 250000000000000 : ℝ) ≤ Real.log (345217 / 200000 : ℝ) ∧ Real.log (345217 / 200000 : ℝ) ≤ (109171167810529 / 200000000000000 : ℝ) := by
  have hz := log_series_bounds (3106953 / 3125000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (345217 / 200000 : ℝ) (3106953 / 3125000 : ℝ) 0 3 0 2 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc60 : (55187255217709 / 100000000000000 : ℝ) ≤ Real.log (1041901 / 600000 : ℝ) ∧ Real.log (1041901 / 600000 : ℝ) ≤ (551872553777091 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (3125703 / 3125000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1041901 / 600000 : ℝ) (3125703 / 3125000 : ℝ) 0 3 0 2 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc61 : (557853282445759 / 1000000000000000 : ℝ) ≤ Real.log (1048151 / 600000 : ℝ) ∧ Real.log (1048151 / 600000 : ℝ) ≤ (1743291512643 / 3125000000000 : ℝ) := by
  have hz := log_series_bounds (3144453 / 3125000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (1048151 / 600000 : ℝ) (3144453 / 3125000 : ℝ) 0 3 0 2 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc62 : (281899228162849 / 500000000000000 : ℝ) ≤ Real.log (351467 / 200000 : ℝ) ∧ Real.log (351467 / 200000 : ℝ) ≤ (563798457525699 / 1000000000000000 : ℝ) := by
  have hz := log_series_bounds (3163203 / 3200000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (351467 / 200000 : ℝ) (3163203 / 3200000 : ℝ) 4 0 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma logc63 : (183844087178951 / 200000000000000 : ℝ) ≤ Real.log (501467 / 200000 : ℝ) ∧ Real.log (501467 / 200000 : ℝ) ≤ (229805109073689 / 250000000000000 : ℝ) := by
  have hz := log_series_bounds (501467 / 500000 : ℝ) 8 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ] at hz
  have hd := log_decomp (501467 / 200000 : ℝ) (501467 / 500000 : ℝ) 0 1 0 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := abs_le.mp Real.log_two_near_10
  have h3 := abs_le.mp Real.log_three_near_10
  have h5 := abs_le.mp Real.log_five_near_10
  norm_num at h2 h3 h5 hd
  constructor <;> linarith [hz.1, hz.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]


lemma Phi_x0_le : Phi (151467 / 200000) ≤ -188351 / 10000 := by
  have h0 := logc0
  have h1 := logc1
  have h2 := logc2
  have h3 := logc3
  have h4 := logc4
  have h5 := logc5
  have h6 := logc6
  have h7 := logc7
  have h8 := logc8
  have h9 := logc9
  have h10 := logc10
  have h11 := logc11
  have h12 := logc12
  have h13 := logc13
  have h14 := logc14
  have h15 := logc15
  have h16 := logc16
  have h17 := logc17
  have h18 := logc18
  have h19 := logc19
  have h20 := logc20
  have h21 := logc21
  have h22 := logc22
  have h23 := logc23
  have h24 := logc24
  have h25 := logc25
  have h26 := logc26
  have h27 := logc27
  have h28 := logc28
  have h29 := logc29
  have h30 := logc30
  have h31 := logc31
  have h32 := logc32
  have h33 := logc33
  have h34 := logc34
  have h35 := logc35
  have h36 := logc36
  have h37 := logc37
  have h38 := logc38
  have h39 := logc39
  have h40 := logc40
  have h41 := logc41
  have h42 := logc42
  have h43 := logc43
  have h44 := logc44
  have h45 := logc45
  have h46 := logc46
  have h47 := logc47
  have h48 := logc48
  have h49 := logc49
  have h50 := logc50
  have h51 := logc51
  have h52 := logc52
  have h53 := logc53
  have h54 := logc54
  have h55 := logc55
  have h56 := logc56
  have h57 := logc57
  have h58 := logc58
  have h59 := logc59
  have h60 := logc60
  have h61 := logc61
  have h62 := logc62
  have h63 := logc63
  simp only [Phi, F, blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  linarith [h63.2, h0.1, h62.1, h1.2, h61.1, h2.2, h60.1, h3.2, h59.1, h4.2, h58.1, h5.2, h57.1, h6.2, h56.1, h7.2, h55.1, h8.2, h54.1, h9.2, h53.1, h10.2, h52.1, h11.2, h51.1, h12.2, h50.1, h13.2, h49.1, h14.2, h48.1, h15.2, h47.1, h16.2, h46.1, h17.2, h45.1, h18.2, h44.1, h19.2, h43.1, h20.2, h42.1, h21.2, h41.1, h22.2, h40.1, h23.2, h39.1, h24.2, h38.1, h25.2, h37.1, h26.2, h36.1, h27.2, h35.1, h28.2, h34.1, h29.2, h33.1, h30.2, h32.1, h31.2]


lemma dPhi_x0_ge : -1 / 500 ≤ dPhi (151467 / 200000) := by
  have h0 := logc0
  have h1 := logc1
  have h2 := logc2
  have h3 := logc3
  have h4 := logc4
  have h5 := logc5
  have h6 := logc6
  have h7 := logc7
  have h8 := logc8
  have h9 := logc9
  have h10 := logc10
  have h11 := logc11
  have h12 := logc12
  have h13 := logc13
  have h14 := logc14
  have h15 := logc15
  have h16 := logc16
  have h17 := logc17
  have h18 := logc18
  have h19 := logc19
  have h20 := logc20
  have h21 := logc21
  have h22 := logc22
  have h23 := logc23
  have h24 := logc24
  have h25 := logc25
  have h26 := logc26
  have h27 := logc27
  have h28 := logc28
  have h29 := logc29
  have h30 := logc30
  have h31 := logc31
  have h32 := logc32
  have h33 := logc33
  have h34 := logc34
  have h35 := logc35
  have h36 := logc36
  have h37 := logc37
  have h38 := logc38
  have h39 := logc39
  have h40 := logc40
  have h41 := logc41
  have h42 := logc42
  have h43 := logc43
  have h44 := logc44
  have h45 := logc45
  have h46 := logc46
  have h47 := logc47
  have h48 := logc48
  have h49 := logc49
  have h50 := logc50
  have h51 := logc51
  have h52 := logc52
  have h53 := logc53
  have h54 := logc54
  have h55 := logc55
  have h56 := logc56
  have h57 := logc57
  have h58 := logc58
  have h59 := logc59
  have h60 := logc60
  have h61 := logc61
  have h62 := logc62
  have h63 := logc63
  simp only [dPhi, blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  linarith [h63.1, h0.2, h62.2, h1.1, h61.2, h2.1, h60.2, h3.1, h59.2, h4.1, h58.2, h5.1, h57.2, h6.1, h56.2, h7.1, h55.2, h8.1, h54.2, h9.1, h53.2, h10.1, h52.2, h11.1, h51.2, h12.1, h50.2, h13.1, h49.2, h14.1, h48.2, h15.1, h47.2, h16.1, h46.2, h17.1, h45.2, h18.1, h44.2, h19.1, h43.2, h20.1, h42.2, h21.1, h41.2, h22.1, h40.2, h23.1, h39.2, h24.1, h38.2, h25.1, h37.2, h26.1, h36.2, h27.1, h35.2, h28.1, h34.2, h29.1, h33.2, h30.1, h32.2, h31.1]


lemma dPhi_x0_le : dPhi (151467 / 200000) ≤ 0 := by
  have h0 := logc0
  have h1 := logc1
  have h2 := logc2
  have h3 := logc3
  have h4 := logc4
  have h5 := logc5
  have h6 := logc6
  have h7 := logc7
  have h8 := logc8
  have h9 := logc9
  have h10 := logc10
  have h11 := logc11
  have h12 := logc12
  have h13 := logc13
  have h14 := logc14
  have h15 := logc15
  have h16 := logc16
  have h17 := logc17
  have h18 := logc18
  have h19 := logc19
  have h20 := logc20
  have h21 := logc21
  have h22 := logc22
  have h23 := logc23
  have h24 := logc24
  have h25 := logc25
  have h26 := logc26
  have h27 := logc27
  have h28 := logc28
  have h29 := logc29
  have h30 := logc30
  have h31 := logc31
  have h32 := logc32
  have h33 := logc33
  have h34 := logc34
  have h35 := logc35
  have h36 := logc36
  have h37 := logc37
  have h38 := logc38
  have h39 := logc39
  have h40 := logc40
  have h41 := logc41
  have h42 := logc42
  have h43 := logc43
  have h44 := logc44
  have h45 := logc45
  have h46 := logc46
  have h47 := logc47
  have h48 := logc48
  have h49 := logc49
  have h50 := logc50
  have h51 := logc51
  have h52 := logc52
  have h53 := logc53
  have h54 := logc54
  have h55 := logc55
  have h56 := logc56
  have h57 := logc57
  have h58 := logc58
  have h59 := logc59
  have h60 := logc60
  have h61 := logc61
  have h62 := logc62
  have h63 := logc63
  simp only [dPhi, blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  linarith [h63.2, h0.1, h62.1, h1.2, h61.1, h2.2, h60.1, h3.2, h59.1, h4.2, h58.1, h5.2, h57.1, h6.2, h56.1, h7.2, h55.1, h8.2, h54.1, h9.2, h53.1, h10.2, h52.1, h11.2, h51.1, h12.2, h50.1, h13.2, h49.1, h14.2, h48.1, h15.2, h47.1, h16.2, h46.1, h17.2, h45.1, h18.2, h44.1, h19.2, h43.1, h20.2, h42.1, h21.2, h41.1, h22.2, h40.1, h23.2, h39.1, h24.2, h38.1, h25.2, h37.1, h26.2, h36.1, h27.2, h35.1, h28.2, h34.1, h29.2, h33.1, h30.2, h32.1, h31.2]

end BetaIrr.Fifteen.Size
