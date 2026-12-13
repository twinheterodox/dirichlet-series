module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/GenericMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.GenericRankBound
public import Beta38.Rank.GenericGram
public import Beta38.Rank.GenericMinor

@[expose] public section

namespace Beta38.Rank

theorem genericRank : GenericRankProp := by
  intro K _ _ L B m hB hrel hexcl
  exact hankel_rank_bound_of_finite_exclusion L B m hB hrel hexcl

theorem gramRank : GramRankProp := by
  intro L N
  exact gramRank_generic L N

theorem minorSelect : MinorSelectProp := by
  intro N k A hk
  exact rank_selects_nonzero_minor A hk

end Beta38.Rank
