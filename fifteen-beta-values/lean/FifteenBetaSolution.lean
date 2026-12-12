module

public import FifteenBeta

@[expose] public section

namespace FifteenBeta

/-- Theorem 1.1. At least one of β(4), β(6), …, β(32) is irrational. -/
theorem four_to_thirty_two :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 16 ∧ Irrational (PoweredBeta.beta (2*j)) :=
  of_bounds (estimates BetaIrr.Fifteen.CertA.full_integral (by decide))

end FifteenBeta
