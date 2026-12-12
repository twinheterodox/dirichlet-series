# Irrational values of Dirichlet series with periodic coefficients

**twinheterodox** · [Hexagon 2611.00615v1](https://hexagonmath.org/2611.00615v1) · [Paper](../output/pdf/periodic-dirichlet-values.pdf) · [Lean statements](PeriodicDirichletChallenge.lean)

Theorem 1.1 gives a single threshold for both parities and all nonzero
rational profiles of period $D$. It also describes the values whose
parity matches the reflection symmetry of the profile.

| Lean result | Scope |
| --- | --- |
| [irrational_count](PeriodicDirichlet/Finish.lean) | Both lower bounds, including the stronger constant for profiles supported on units. The cutoff may be odd or even. |
| [few_zeros](PeriodicDirichlet/ZeroCount.lean) | Every finite set of zero exponents $j\ge 2$ has fewer than $D$ elements. This proof works across the two parities together. |
| [independent](PeriodicDirichlet/Matching.lean) | For matching parity, the nonzero values at distinct exponents are linearly independent over the algebraic numbers. |

The series in [Basic](PeriodicDirichlet/Basic.lean) starts at index zero.
For $j\ge 2$ the extra term vanishes by Lean's convention for division
by zero. The profile is a function on the residue classes modulo $D$.

## Proof

For matching parity, [Fourier expansion](PeriodicDirichlet/Fourier.lean)
reduces the values to algebraic multiples of powers of π. The zero bound
uses a [Mellin integral](PeriodicDirichlet/Mellin.lean) and a sparse
polynomial that controls the sign of the integrand.

For the other case, [the finite criterion](PeriodicDirichlet/Finite.lean)
uses the first discrepancy between reflected weights. A further linear
constraint cancels the endpoint contributions. [Periodic grids](PeriodicDirichlet/System.lean)
constructed from finite sets of primes recover both leading constants.
The proof reuses [the asymptotic beta project](../../asymptotic-even-beta-counts/lean/)
and its [shared library](../../beta-common/lean/).

The support corollary for arbitrary sets of divisors and the simultaneous
projection argument are outside these three statements.

## Verification

Clone the full repository to preserve the relative Lake dependencies.
With Lean and Mathlib pinned to 4.36.0, run the following from
`periodic-dirichlet-values/lean`.

```sh
lake exe cache get
sh compare.sh
```

[compare.sh](compare.sh) builds the independent Challenge and the
[Solution](PeriodicDirichletSolution.lean), exports each and runs Comparator.
Only the Challenge has proof placeholders. The [configuration](comparator.json)
permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE) · [Upstream attribution and changes](NOTICE)
