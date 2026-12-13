module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonAssembly
public import Beta38.Rank.PearsonRel
public import Beta38.Rank.ClassifyReal
public import Beta38.Rank.ClassifyDim

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Beta38.Rank.PE

theorem pearsonRel : PearsonRelProp :=
  pearsonRel_of cPart_pearson_all rPart_pearson

theorem classify (hI : IndepProp) : ClassifyProp :=
  classify_of hI cPart_finitePearson complexify_finitePearson finitePearson_complex_dim

end Beta38.Rank
