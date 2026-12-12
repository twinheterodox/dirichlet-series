module

public import FifteenBeta
public import BetaIntervals.SeedNonzero

@[expose] public section
namespace BetaIntervals
open FifteenBeta

/-- At least one of β(6), β(8), …, β(66) is irrational. -/
theorem six_to_sixty_six :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 33 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  obtain ⟨j, hj, hi⟩ := criterion (q := 2) (by decide)
    (estimates BetaIrr.Fifteen.CertA.full_integral (by decide))
    (IntervalSeed.second (by decide))
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hi⟩

/-- At least one of β(8), β(10), …, β(98) is irrational. -/
theorem eight_to_ninety_eight :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ 49 ∧ Irrational (PoweredBeta.beta (2*j)) := by
  obtain ⟨j, hj, hi⟩ := criterion (q := 3) (by decide)
    (estimates BetaIrr.Fifteen.CertA.full_integral (by decide))
    (IntervalSeed.third (by decide))
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hi⟩

end BetaIntervals
