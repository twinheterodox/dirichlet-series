module

public import BetaIntervals.SeedFactors

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem factors88 : numCode 88 = ⟨40, 35, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 88 = ⟨1, 19, [-2]⟩ := by decide +kernel

theorem factors89 : numCode 89 = ⟨40, 61, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 89 = ⟨1, 65, [-2]⟩ := by decide +kernel

theorem factors90 : numCode 90 = ⟨40, 49, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 90 = ⟨1, 64, [-2]⟩ := by decide +kernel

theorem factors91 : numCode 91 = ⟨40, 5, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 91 = ⟨1, 12, [-2]⟩ := by decide +kernel

end FifteenBeta.IntervalSeed
