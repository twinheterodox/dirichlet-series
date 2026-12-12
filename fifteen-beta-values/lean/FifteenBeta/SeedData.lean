module

public import FifteenBeta.SeedFactors

@[expose] public section
namespace FifteenBeta.Seed

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem factors77 : numCode 77 = ⟨34, 48, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 77 = ⟨1, 59, [-2]⟩ := by decide +kernel

theorem factors78 : numCode 78 = ⟨34, 16, [-1,1,-3,-1,1,-3,-1,1,-3,-2,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 78 = ⟨1, 5, [-2]⟩ := by decide +kernel

theorem factors79 : numCode 79 = ⟨34, 45, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 79 = ⟨1, 56, [-2]⟩ := by decide +kernel

theorem factors80 : numCode 80 = ⟨34, 13, [-1,-3,1,-1,-3,1,-1,-3,1,0,0,0,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 80 = ⟨1, 2, [-2]⟩ := by decide +kernel

end FifteenBeta.Seed
