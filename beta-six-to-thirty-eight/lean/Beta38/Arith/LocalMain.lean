module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalSmall

@[expose] public section

namespace Beta38.Arith

theorem localBound : LocalProp :=
  LO.localBound_of LO.ratMat_entry LO.classSum LO.classMinor LO.class0Minor LO.h0Bound

theorem smallPrime : SmallPrimeProp :=
  LO.smallPrime_of LO.smallEntry

end Beta38.Arith
