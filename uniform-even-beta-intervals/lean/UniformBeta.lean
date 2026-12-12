module

public import UniformBeta.Integral
public import UniformBeta.Certified

@[expose] public section
namespace UniformBeta

theorem initial_valid : Valid initial := Numeric.certified Cost.full_integral Numeric.initial_checked

theorem bands_valid : Valid bands := Numeric.certified Cost.full_integral Numeric.bands_checked

/-- Theorem 1.1, including the rounding of the upper endpoint. -/
theorem all_intervals (q : ℕ) (hq : 1 ≤ q) :
    ∃ s : ℕ, Even s ∧ 2*q+2 ≤ s ∧ s ≤ 2*(33*q/2) ∧ Irrational (PoweredBeta.beta s) := all_of_valid initial_valid bands_valid q hq

/-- Theorem 1.2, an absolute additive constant. -/
theorem asymptotic_interval :
    ∃ C : ℝ, ∀ m : ℕ, Odd m → ∃ s : ℕ, Even s ∧ m+1 ≤ s ∧
      (s : ℝ) ≤ (299 / 20 : ℝ)*m+C ∧ Irrational (PoweredBeta.beta s) := asymptotic_of_valid initial_valid bands_valid

/-- Theorem 1.2, the explicit threshold and strict upper bound. -/
theorem effective_interval (m : ℕ) (hm : Odd m) (hl : 4000000001 ≤ m) :
    ∃ s : ℕ, Even s ∧ m+1 ≤ s ∧ s < 15*m ∧ Irrational (PoweredBeta.beta s) := effective_of_valid bands_valid m hm hl

end UniformBeta
