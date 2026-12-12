module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors72 : numCode 72 = ⟨40, 62, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 72 = ⟨1, 55, [-2]⟩ := by decide +kernel

theorem factors73 : numCode 73 = ⟨40, 18, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 73 = ⟨1, 3, [-2]⟩ := by decide +kernel

theorem factors74 : numCode 74 = ⟨40, 6, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 74 = ⟨1, 2, [-2]⟩ := by decide +kernel

theorem factors75 : numCode 75 = ⟨40, 32, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 75 = ⟨1, 48, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
