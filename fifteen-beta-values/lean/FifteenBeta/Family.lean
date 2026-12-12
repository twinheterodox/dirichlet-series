module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import BetaIrrational.FamilyI3

@[expose] public section

namespace BetaIrr.Fifteen

open Filter Topology Finset
open scoped BigOperators

/-- Pole blocks `(k, m)`: offset `δ = k/96`, multiplicity `m`. -/
def blocks : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1),
   (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1),
   (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1),
   (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1), (30, 1)]

/-- The progression `n = 96 (m+1)` (`q = 96`, avoiding `n = 0`). -/
def nOf (m : ℕ) : ℕ := 96 * (m + 1)

/-- `G = Σ_j m_j (1 - 2δ_j) - 6r - μ_in`. -/
def G : ℚ := 221 / 16

/-- `S = Σ_j m_j = 31`, so `N = S + 1 = 32` (S odd). -/
lemma S_eq : (blocks.map Prod.snd).sum = 31 := by decide

/-- `G` agrees with its definition from the parameters (`r = 3/4`, `μ_in = 3`). -/
lemma G_eq : G = (blocks.map (fun b => (b.2 : ℚ) * (1 - 2 * ((b.1 : ℚ) / 96)))).sum
    - 6 * (3 / 4) - 3 := by
  norm_num [G, blocks]

/-- **(H1)** `G > 0`. -/
lemma H1 : 0 < G := by norm_num [G]

/-- **(H6)** `q (G + 1) = 1422` is even, so the parity factor `e` is the same for all `n ∈ 96ℕ`
(here `e = 1`, since `S` is odd). -/
lemma H6 : (96 : ℚ) * (G + 1) = 2 * 711 := by norm_num [G]

/-- Every block offset satisfies `δ < 1/2` (`k < 48`), so each block `[k(m+1), n - k(m+1)]` is
nonempty and contains the centre. -/
lemma blocks_lt : ∀ b ∈ blocks, b.1 < 48 := by decide

/-- The concrete rational function `R_n(t)` of PROOF_BETA §1 for `n = 96 (m+1)`:
`(2t + n + 1) · Π_{l = -(1+r)n-1}^{rn} (t - l)^3 /`
`Π_j Π_{k = δ_j n}^{(1-δ_j) n} (t + k + 1/2)^{m_j}`,
with `(1+r) n = 168 (m+1)`, `r n = 72 (m+1)`, `δ_j n = k_j (m+1)`. -/
noncomputable def R (m : ℕ) (t : ℝ) : ℝ :=
  (2 * t + (nOf m : ℝ) + 1) *
    (∏ l ∈ Icc (-(168 * ((m : ℤ) + 1)) - 1) (72 * ((m : ℤ) + 1)), (t - (l : ℝ)) ^ 3) /
    (blocks.map (fun b =>
      (∏ k ∈ Icc (b.1 * (m + 1)) (nOf m - b.1 * (m + 1)),
        (t + (k : ℝ) + 1 / 2)) ^ b.2)).prod

end BetaIrr.Fifteen
