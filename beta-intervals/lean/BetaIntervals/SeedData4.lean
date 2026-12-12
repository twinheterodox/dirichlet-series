module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors84 : numCode 84 = ⟨40, 14, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 84 = ⟨1, 59, [-2]⟩ := by decide +kernel

theorem factors85 : numCode 85 = ⟨40, 61, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 85 = ⟨1, 12, [-2]⟩ := by decide +kernel

theorem factors86 : numCode 86 = ⟨40, 16, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 86 = ⟨1, 28, [-2]⟩ := by decide +kernel

theorem factors87 : numCode 87 = ⟨40, 37, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 87 = ⟨1, 11, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
