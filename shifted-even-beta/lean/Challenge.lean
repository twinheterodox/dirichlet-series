module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace ShiftedEvenBeta

/-- Dirichlet's beta function at a natural argument. -/
noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

/-- The half-indices of even exponents strictly above m and at most s. -/
def indices (m s : ℕ) : Finset ℕ :=
  Finset.Icc (m / 2 + 1) (s / 2)

noncomputable def irrationalCount (m s : ℕ) : ℕ := by
  classical
  exact ((indices m s).filter fun j ↦ Irrational (beta (2 * j))).card

/-- Number of reduced odd grid fractions for B rows. -/
def oddTotientSum (B : ℕ) : ℕ :=
  ∑ d ∈ (Finset.Icc 1 (2 * B - 1)).filter Odd, Nat.totient d

noncomputable def multiplier (B : ℕ) : ℕ :=
  1 + 2 * ⌈(oddTotientSum B : ℝ) * (9 + (40 / 9) * Real.log (↑(2 * B - 1 : ℕ)))⌉₊

noncomputable def sharpEndpoint (m : ℕ) : ℕ :=
  m - 1 + 2 * ⌈(879 * (m : ℝ) - 50) / 100⌉₊

/-- Triples (m, B, s) in the paper's supplementary table of certificates. -/
def endpoints : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, 18), (3, 1, 54), (5, 1, 92),
   (7, 1, 128), (19, 1, 352), (99, 1, 1838),
   (1, 2, 70), (3, 2, 212), (19, 2, 1344),
   (1, 3, 186), (3, 3, 558), (19, 3, 3538),
   (1, 4, 360), (3, 4, 1086), (19, 4, 6878),
   (1, 5, 554), (3, 5, 1664), (19, 5, 10546),
   (1, 10, 2794), (3, 10, 8384), (19, 10, 53110)}

/-- Theorem 1.1. At least one irrational value through 19m − 1. -/
theorem one_irrational {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (19 * m - 1) := by
  sorry

/-- Theorem 1.2. A linear endpoint for every requested count. -/
theorem interval_count {m B : ℕ} (hm : Odd m) (hB : 0 < B) :
    B ≤ irrationalCount m (multiplier B * m - 1) := by
  sorry

/-- Appendix B. The sharper uniform one-value bound. -/
theorem sharp_one {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (sharpEndpoint m) ∧ 100 * sharpEndpoint m < 1858 * m := by
  sorry

/-- Individual intervals from the paper and the ancillary certificates. -/
theorem individual_counts {m B s : ℕ} (h : (m, B, s) ∈ endpoints) :
    B ≤ irrationalCount m s := by
  sorry

end ShiftedEvenBeta
