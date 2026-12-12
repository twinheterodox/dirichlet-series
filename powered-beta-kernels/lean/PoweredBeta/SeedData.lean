module

public import PoweredBeta.SeedFactors

@[expose] public section
namespace PoweredBeta.Seed

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem factors371 : numCode 371 = ⟨26, 114, [-1,1,-3,3,-5,-1,1,-3,3,-5,-1,1,-3,3,-5,-2,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 371 = ⟨1, 78, [-2]⟩ := by decide +kernel

theorem factors372 : numCode 372 = ⟨26, 178, [-1,1,-3,3,-5,-1,1,-3,3,-5,-1,1,-3,3,-5,-2,-2,0,-2,0,-2,0,-2,0,-2,0]⟩ ∧
    denCode 372 = ⟨1, 141, [-2]⟩ := by decide +kernel

theorem factors377 : numCode 377 = ⟨26, 91, [-1,-3,1,-5,3,-1,-3,1,-5,3,-1,-3,1,-5,3,0,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 377 = ⟨1, 128, [-2]⟩ := by decide +kernel

theorem factors378 : numCode 378 = ⟨26, 155, [-1,-3,1,-5,3,-1,-3,1,-5,3,-1,-3,1,-5,3,0,0,-2,0,-2,0,-2,0,-2,0,-2]⟩ ∧
    denCode 378 = ⟨1, 191, [-2]⟩ := by decide +kernel

end PoweredBeta.Seed
