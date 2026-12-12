# Irrational values of Dirichlet series with growing period

**twinheterodox** · [Hexagon 2611.00624v1](https://hexagonmath.org/2611.00624v1) · [Paper](../output/pdf/growing-period-dirichlet-values.pdf) · [Lean statements](GrowingPeriodChallenge.lean)

For each fixed $0 < \eta, \varepsilon < 1$, one threshold works for every
$D \le s^{1-\eta}$, every nonzero rational profile on the residue classes
modulo $D$ and both parities. The profile and period may change with $s$.

| Lean result | Scope |
| --- | --- |
| [irrational_count](GrowingPeriod/Finish.lean) | Theorem 1.1, including the improved bound when the profile vanishes on nonunits. |
| [universal_count](GrowingPeriod/Universal.lean) | Equation (1.3), with coefficient $\pi\sqrt{2/3}$ and the period in the denominator. |
| [sparse_five](GrowingPeriod/Five.lean) | Corollary 6.1, with coefficient $4\sqrt{K_5/3}$ for support contained in either pair modulo five. |

## Proof

The [fixed-period project](../../periodic-dirichlet-values/lean/) supplies
the series, counts and Euler factors together with the matching-parity
argument. For exponents at least two the index-zero term in the formal
series vanishes by Lean's convention for division by zero.

[Grids](GrowingPeriod/Grids.lean) uses a finite set of primes whose size is
independent of the period. The [uniform estimates](GrowingPeriod/Limits.lean)
control the cutoff and denominator cost. The [Euler factors](GrowingPeriod/Factors.lean)
then recover the constants in the paper.

For period five, [Pairs](GrowingPeriod/Pairs.lean) uses multiplication by
a unit reducing to two to exchange the two numerator classes. A second
grid covers [complementary numerators](GrowingPeriod/Double.lean).
[Selected](GrowingPeriod/Selected.lean) adapts the determinant argument to
a reflection-stable subset of the fractions. The proof bounds the number
of shifts from above, which suffices for the stated coefficient.

## Verification

Clone the full repository to preserve the relative Lake dependencies.
With Lean and Mathlib pinned to 4.36.0, run the following from
`growing-period-dirichlet-values/lean`.

```sh
lake exe cache get
sh compare.sh
```

[compare.sh](compare.sh) builds the independent Challenge and the
[Solution](GrowingPeriodSolution.lean), exports each and runs Comparator.
Only the Challenge has proof placeholders. The [configuration](comparator.json)
permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE)
