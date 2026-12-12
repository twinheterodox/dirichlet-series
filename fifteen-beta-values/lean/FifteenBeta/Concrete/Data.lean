module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import BetaIrrational.Expansion
public import FifteenBeta.Family
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section


namespace BetaIrr.Fifteen

open Finset PowerSeries
open scoped BigOperators

/-- Block membership count `B_k = Σ_j m_j [δ_j n ≤ k ≤ (1-δ_j) n]`. -/
def Bk (m k : ℕ) : ℕ :=
  (blocks.map (fun b => if b.1 * (m + 1) ≤ k ∧ k ≤ nOf m - b.1 * (m + 1) then b.2 else 0)).sum

/-- The numerator part of `f_k(t₀ + X)` as a polynomial-valued power series over ℚ. -/
noncomputable def numSeries (m k : ℕ) : PowerSeries ℚ :=
  (C ((nOf m : ℚ) - 2 * k) + 2 * X) *
    ∏ l ∈ Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1)),
      (C (-(k : ℚ) - 1 / 2 - l) + X) ^ 3

/-- The pole part: `Π_j Π_{k' ∈ block j, k' ≠ k} (k' - k + X)^{-1}`. -/
noncomputable def denSeries (m k : ℕ) : PowerSeries ℚ :=
  (blocks.map (fun b =>
    (∏ k' ∈ (Icc (b.1 * (m + 1)) (nOf m - b.1 * (m + 1))).erase k,
      (C ((k' : ℚ) - k) + X)⁻¹) ^ b.2)).prod

/-- `f_k(t₀ + X)` as a power series over ℚ. -/
noncomputable def fSeries (m k : ℕ) : PowerSeries ℚ := numSeries m k * denSeries m k

/-- `a_{i,k} = [X^{B_k - i}] f_k(t₀ + X)` for `1 ≤ i ≤ B_k`, else `0`. -/
noncomputable def a (m i k : ℕ) : ℚ :=
  if 1 ≤ i ∧ i ≤ Bk m k then coeff (Bk m k - i) (fSeries m k) else 0

/-- The partial-fraction data of `R_n` (`I = S = 31`, `K = n`). -/
noncomputable def pf (m : ℕ) : PFData where
  I := 31
  K := nOf m
  a := a m

end BetaIrr.Fifteen
