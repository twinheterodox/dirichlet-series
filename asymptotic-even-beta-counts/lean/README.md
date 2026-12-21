# An asymptotic lower bound for the number of irrational even beta values

[Hexagon 2611.00600v1](https://hexagonmath.org/2611.00600v1) · [Paper](../output/pdf/asymptotic-even-beta-counts.pdf) · [Challenge](AsymptoticBetaChallenge.lean) · [Solution](AsymptoticBetaSolution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

Theorem 1.1 counts the indices $1 \le j \le s/2$ for which $\beta(2j)$
is irrational. For any $\varepsilon>0$ and all sufficiently large even
$s$, that count is at least

$$
\left(2\sqrt{\frac{\zeta(2)\zeta(3)}{3\zeta(6)}}-\varepsilon\right)
\sqrt{\frac{s\log\log s}{\log s}}.
$$

The [independent statements](AsymptoticBetaChallenge.lean) define the beta
and zeta values by their series. The cutoff is existential.

```lean
theorem AsymptoticBeta.irrational_count (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤ (irrationalCount s : ℝ)
```

## Finite omissions

[AsymptoticBeta.omit_finite](AsymptoticBeta/Omissions.lean) removes any fixed finite set of indices $j$. The count falls by at most the size of that set. Apply Theorem 1.1 with half the error and use the divergence of the scale to absorb that fixed loss. The leading constant is unchanged.

[AsymptoticBeta.omit_initial](AsymptoticBeta/Omissions.lean) gives the bound directly for the list starting at $\beta(2m+2)$, for every fixed $m$.

## Proof

The [final argument](AsymptoticBeta/Finish.lean) supposes that too few
indices give irrational values. It constructs a nonzero integer determinant
whose absolute value is strictly less than one.

- [Finite grids](AsymptoticBeta/Grid.lean) use a fixed set of odd primes.
  Their periodic structure gives a direct count. The
  [Euler product](AsymptoticBeta/Euler.lean) and
  [optimization](AsymptoticBeta/Reduction.lean) recover the leading constant
  as the set of primes grows. This avoids importing an asymptotic formula
  for inverse totients.
- The [rank argument](AsymptoticBeta/Rank.lean) uses a real recurrence.
  A rank defect would give a [periodic quotient](AsymptoticBeta/Periodic.lean)
  of transforms. The behavior at translated poles rules this out.
- [Partial fractions](AsymptoticBeta/Expansion.lean) and
  [integer weights](AsymptoticBeta/Eliminate.lean) cancel the irrational
  beta terms. The [arithmetic argument](AsymptoticBeta/Bridge.lean)
  clears the remaining denominators using the shared
  [coefficient lemmas](../../beta-common/lean/BetaCommon/BlockCoefficients.lean).
- The [minor bound](AsymptoticBeta/Minor.lean) puts the absolute value of
  the scaled determinant strictly between zero and one.

The [registered version](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000039&version=1) covers the [original statement](https://github.com/twinheterodox/dirichlet-series/blob/051f0e3885a25eb5450a625cda930b1ee7f1222b/asymptotic-even-beta-counts/lean/README.md). This revision adds the two results on finite omissions.

## Reproduce the check

Check out the full repository to include the sibling package
[beta-common](../../beta-common/lean/). From
`asymptotic-even-beta-counts/lean` run

```sh
lake exe cache get
sh compare.sh
```

The [script](compare.sh) builds the Challenge and Solution, exports both
with `leanexport` and runs Comparator. Only the Challenge contains proof
placeholders. The [configuration](comparator.json) allows `propext`,
`Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
