module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors92 : numCode 92 = ⟨40, 10, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 92 = ⟨1, 7, [-2]⟩ := by decide +kernel

theorem factors93 : numCode 93 = ⟨40, 3, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 93 = ⟨1, 55, [-2]⟩ := by decide +kernel

theorem factors94 : numCode 94 = ⟨40, 56, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2]⟩ ∧
    denCode 94 = ⟨1, 41, [-2]⟩ := by decide +kernel

theorem factors95 : numCode 95 = ⟨40, 29, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2]⟩ ∧
    denCode 95 = ⟨1, 29, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
