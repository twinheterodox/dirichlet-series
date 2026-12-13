module

public import Beta38.Ident.Main
public import Beta38.Rank.Assembly
public import Beta38.Rank.GenericMain
public import Beta38.Rank.PearsonMain
public import Beta38.Rank.IndepMain

@[expose] public section

namespace Beta38

open Rank

theorem rankProp : RankProp :=
  rankProp_of Ident.fExpansion genericRank gramRank minorSelect pearsonRel (classify indep) indep

end Beta38
