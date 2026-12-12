module

public import PoweredBeta
public import PoweredBeta.Bound.Integral

@[expose] public section
namespace PoweredBeta

open BetaIrr.I3

/-- The arithmetic constant, verified from the upper sums on 3098 open intervals. -/
theorem arithmetic_certificate : IntegralBound :=
  Bound.full_integral

/-- Corollary 7, with the rational seed given by its partial fractions. -/
theorem power_criterion (q : ℕ) (hq : 0 < q) (hs : NonzeroSeed q) :
    ∃ j ∈ targets q, Irrational (beta (2*j)) :=
  from_certificates arithmetic_certificate hq ((nonzeroSeed_iff hq).mp hs)

/-- The three finite nonvanishing tests of Section 5. -/
theorem seed_cases : NonzeroSeed 1 ∧ NonzeroSeed 2 ∧ NonzeroSeed 3 :=
  ⟨(nonzeroSeed_iff (by decide)).mpr (Seed.first (by decide)),
    (nonzeroSeed_iff (by decide)).mpr (Seed.square (by decide)),
    (nonzeroSeed_iff (by decide)).mpr (Seed.cube (by decide))⟩

/-- Theorem 1, first interval. -/
theorem six_to_seventy_four :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 37 ∧ Irrational (beta (2 * j)) := by
  obtain ⟨j,hj,hirr⟩ := from_certificates arithmetic_certificate (by decide : 0 < 2)
    (Seed.square (by decide))
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hirr⟩

/-- Theorem 1, second interval. -/
theorem eight_to_one_hundred_ten :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ 55 ∧ Irrational (beta (2 * j)) := by
  obtain ⟨j,hj,hirr⟩ := from_certificates arithmetic_certificate (by decide : 0 < 3)
    (Seed.cube (by decide))
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hirr⟩

end PoweredBeta
