# Irrational even beta values in shifted intervals

twinheterodox

Prepared with Codex

Lean formalization of [Hexagon 2611.00160v2](https://hexagonmath.org/2611.00160v2).

For every positive odd $m$, at least one of
$\beta(m+1),\beta(m+3),\ldots,\beta(19m-1)$ is irrational.
For example, when $m=3$ the sharper calculation reaches $\beta(54)$.
The general theorem gives a linear upper endpoint for any prescribed
number of irrational values.

## Verified statements

[Challenge.lean](Challenge.lean) defines the series and counts the indices
$j$ with $m<2j\le s$ and $\beta(2j)$ irrational. The proofs in
[Solution.lean](Solution.lean) use the namespace `ShiftedEvenBeta`.

| Source | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | `one_irrational` | At least one through $19m-1$ |
| Theorem 1.2 | `interval_count` | At least $B$ through $C_Bm-1$ for every $B\ge 1$ |
| Appendix B, Proposition B.1 | `sharp_one` | At least one through $s(m)=m-1+2\lceil(879m-50)/100\rceil$, with $s(m)<18.58m$ |
| [Endpoint certificates](../checks/endpoints.json) | `individual_counts` | All 21 triples $(m,B,s)$ in the supplementary table |

The multiplier in Theorem 1.2 is

$$
D_B=\sum_{\substack{1\le d\le 2B-1\\d\text{ odd}}}\varphi(d),
\qquad C_B=1+2\left\lceil D_B\left(9+\frac{40}{9}\log(2B-1)\right)\right\rceil.
$$

## Proof guide

The [counting argument](../../beta-common/lean/BetaCommon/Reduction.lean)
would produce nonzero integers tending to zero if fewer than $B$ of the
specified values were irrational. The [assembly](ShiftedEvenBeta/Assembly.lean)
supplies the required linear forms on the odd grids with bases
$1,3,\ldots,2B-1$.

1. [Seed construction](ShiftedEvenBeta/Seed.lean) makes the last row
   constant nonzero and all earlier ones zero. Evaluating the row
   polynomials at $-1/b$ [separates the rows](ShiftedEvenBeta/Triangular.lean).
   A [midpoint integral](ShiftedEvenBeta/Gram.lean) proves that their
   matrix of constants is nonsingular.
2. [Row integrality](ShiftedEvenBeta/RowIntegrality.lean) and
   [prime dilation](ShiftedEvenBeta/DilationData.lean) control cancellation.
   For nonvanishing it suffices to take primes congruent to 1 modulo
   $4(2B-1)!$. They fix all the reduced grid classes and the alternating signs.
3. [Decay](ShiftedEvenBeta/Decay.lean) uses coefficient bounds for formal
   power series and a summable tail estimate. [Individual.lean](ShiftedEvenBeta/Individual.lean)
   checks all 21 endpoint triples by integer arithmetic in the kernel.

The largest individual test has pole order 53,092. To keep this comparison
small, [LogCheck.lean](ShiftedEvenBeta/LogCheck.lean) bounds the logarithm
of each factor before multiplying by its exponent. It uses the
[earlier count project's logarithm bounds](../../even-beta-counts/lean/EvenBetaCounts/FiniteChecks.lean)
with explicit rounding errors. The auxiliary rational trial points are
each $10^{-8}$ larger than those in the paper's certificates. Lean proves both
strict inequalities again at each new point. The start, count and endpoint
of every interval agree with the paper.

The proof uses $r=2$ throughout. The full dilation formula for arbitrary
large primes and the optimization comparisons for other $r$ lie outside
these four statements.

## Reproduce the verification

Check out the repository with [beta-common](../../beta-common/lean/) present.
From `shifted-even-beta/lean` run

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
targets=$(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])')
lake env leanexport Challenge -- $targets > .lake/challenge.ndjson
lake env leanexport Solution -- $targets > .lake/solution.ndjson
lake comparator --challenge-from-export .lake/challenge.ndjson \
  --solution-from-export .lake/solution.ndjson
```

[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json)
pin Lean and Mathlib 4.36.0. Lake builds the shared package directly from
the same checkout. The standalone Comparator sandbox cannot see sibling
directories, so the commands export both modules from that checkout first.
Regenerate both exports after any source change.

Only the four statements in the Challenge use proof placeholders.
The Solution and its imports have complete proofs. [comparator.json](comparator.json)
permits only `propext`, `Classical.choice` and `Quot.sound`.
[formalization.yaml](formalization.yaml) records the scope and checks.
The configuration path is `shifted-even-beta/lean/comparator.json`.

The repository's [Apache License 2.0](../../LICENSE) covers the Lean sources.
