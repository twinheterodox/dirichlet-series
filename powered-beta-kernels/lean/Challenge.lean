module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace BetaCommon
open Polynomial

noncomputable def poleFactor {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (S : ℕ) (i : Fin n) : Polynomial K := (X - C (x i)) ^ S

noncomputable def otherPoleFactors {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (S : ℕ) (i : Fin n) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i, poleFactor x S j

end BetaCommon

namespace PoweredBeta
open Finset Polynomial BetaCommon
noncomputable section

/-- Dirichlet beta at a natural argument. -/
noncomputable def beta (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ s

/-- Half-indices after 2q differentiations of a kernel of pole order at most 35q. -/
def targets (q : ℕ) : Finset ℕ := Finset.Icc (q + 1) (37 * q / 2)

abbrev Pole (n : ℕ) := Fin (n+1)

def polePoint {n : ℕ} (i : Pole n) : ℚ := -2 * (i.val : ℚ)

def Expands {a n : ℕ} (P : Polynomial ℚ) (c : Pole n → Fin a → ℚ) : Prop :=
  P = ∑ i, otherPoleFactors polePoint a i * ∑ j, c i j • (X - C (polePoint i)) ^ (j : ℕ)

def widths : Finset ℕ :=
  {1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}

def pair (n : ℕ) (z : ℚ) : Polynomial ℚ := (X + C (n : ℚ) - C z) * (X + C (n : ℚ) + C z)

def filler (d : ℕ) : Polynomial ℚ :=
  ∏ k ∈ widths, ∏ j ∈ range (3*k*d), pair (480*d) (480*(d:ℚ) - 2*j)

def numerator (d e : ℕ) : Polynomial ℚ :=
  (X + C ((480*d : ℕ) : ℚ)) *
    (∏ j ∈ range (800*d+e), pair (480*d) (2*(j:ℚ)+1))^3 * filler d

def order {a : ℕ} (m : ℕ) (j : Fin a) : ℕ := a - j.val + (m-1)

def derived {a n : ℕ} (m : ℕ) (c : Pole n → Fin a → ℚ) (i : Pole n) (j : Fin a) : ℚ :=
  ((order m j - 1).choose (m-1) : ℚ) * c i j

def rowConstant {a n : ℕ} (m b : ℕ) (c : Pole n → Fin a → ℚ) : ℚ :=
  -∑ h, ∑ j, (-1 : ℚ)^h.val * derived m c h j * (b : ℚ)^order m j *
    ∑ l ∈ range (h.val*b), (-1 : ℚ)^l / (2 * (l : ℚ) + 1)^order m j

/-- The trimmed rational constant is divided by (2q)!, which preserves nonvanishing. -/
def NonzeroSeed (q : ℕ) : Prop :=
  ∃ c : Pole 480 → Fin (35*q) → ℚ,
    Expands (numerator 1 0 ^ q) c ∧ rowConstant (2*q+1) 1 c ≠ 0

/-- Corollary 7, with the rational seed given by its partial fractions. -/
theorem power_criterion (q : ℕ) (hq : 0 < q) (hs : NonzeroSeed q) :
    ∃ j ∈ targets q, Irrational (beta (2*j)) := by
  sorry

/-- The three finite nonvanishing tests of Section 5. -/
theorem seed_cases : NonzeroSeed 1 ∧ NonzeroSeed 2 ∧ NonzeroSeed 3 := by
  sorry

/-- Theorem 1, first interval. -/
theorem six_to_seventy_four :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 37 ∧ Irrational (beta (2 * j)) := by
  sorry

/-- Theorem 1, second interval. -/
theorem eight_to_one_hundred_ten :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ 55 ∧ Irrational (beta (2 * j)) := by
  sorry

end
end PoweredBeta
