module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors68 : numCode 68 = ⟨40, 38, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0]⟩ ∧
    denCode 68 = ⟨1, 38, [-2]⟩ := by decide +kernel

theorem factors69 : numCode 69 = ⟨40, 11, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0]⟩ ∧
    denCode 69 = ⟨1, 26, [-2]⟩ := by decide +kernel

theorem factors70 : numCode 70 = ⟨40, 64, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 70 = ⟨1, 12, [-2]⟩ := by decide +kernel

theorem factors71 : numCode 71 = ⟨40, 57, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 71 = ⟨1, 60, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
