module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors76 : numCode 76 = ⟨40, 30, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 76 = ⟨1, 56, [-2]⟩ := by decide +kernel

theorem factors77 : numCode 77 = ⟨40, 51, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 77 = ⟨1, 39, [-2]⟩ := by decide +kernel

theorem factors78 : numCode 78 = ⟨40, 6, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 78 = ⟨1, 55, [-2]⟩ := by decide +kernel

theorem factors79 : numCode 79 = ⟨40, 53, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 79 = ⟨1, 8, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
