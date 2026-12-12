module

public import ShiftedEvenBeta

@[expose] public section

namespace ShiftedEvenBeta

private theorem construction : FormsConstruction := forms_of_seed seedConstruction

/-- Theorem 1.1. At least one irrational value through 19m − 1. -/
theorem one_irrational {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (19 * m - 1) :=
  one_of_construction construction hm

/-- Theorem 1.2. A linear endpoint for every requested count. -/
theorem interval_count {m B : ℕ} (hm : Odd m) (hB : 0 < B) :
    B ≤ irrationalCount m (multiplier B * m - 1) :=
  uniform_of_construction construction hm hB

/-- Appendix B. The sharper uniform one-value bound. -/
theorem sharp_one {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (sharpEndpoint m) ∧ 100 * sharpEndpoint m < 1858 * m :=
  sharp_of_construction construction hm

/-- Individual intervals from the paper and the ancillary certificates. -/
theorem individual_counts {m B s : ℕ} (h : (m, B, s) ∈ endpoints) :
    B ≤ irrationalCount m s :=
  individual_of_construction construction h

end ShiftedEvenBeta
