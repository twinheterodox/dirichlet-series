module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors80 : numCode 80 = ⟨40, 45, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 80 = ⟨1, 53, [-2]⟩ := by decide +kernel

theorem factors81 : numCode 81 = ⟨40, 41, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 81 = ⟨1, 29, [-2]⟩ := by decide +kernel

theorem factors82 : numCode 82 = ⟨40, 26, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 82 = ⟨1, 38, [-2]⟩ := by decide +kernel

theorem factors83 : numCode 83 = ⟨40, 22, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 83 = ⟨1, 14, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
