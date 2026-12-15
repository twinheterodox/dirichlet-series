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

The prescribed-support corollary and the results on repeated values and simultaneous detection use the same series.

| Lean result | Scope |
| --- | --- |
| [support_count](PeriodicDirichlet/Support.lean) | The coefficient $2K_D/\sqrt{G_{\mathcal G}}$ for any nonempty set of divisors covering the support. The threshold is uniform over all such sets, profiles and parities. |
| [simultaneous_detection](PeriodicDirichlet/Detection.lean) | A common collection of disjoint sets of exponents for every nonzero profile in a rational subspace. |
| [few_repeats](PeriodicDirichlet/ZeroCount.lean) | At most $D$ integer exponents $j\ge 2$ attain any one real value. |
| [uniform_distinct](PeriodicDirichlet/Distinct.lean) | At least $N_{f,\delta}(s)/D$ distinct irrational values, uniformly in the profile. |
| [fixed_distinct](PeriodicDirichlet/Distinct.lean) | For a fixed nonzero profile the loss in counting distinct values is bounded independently of the parity and upper endpoint. |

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

### How the support changes the constant

For a reduced denominator $b$, write $d=\gcd(b,D)$ and $r=D/d$.
A support class $g$ can contribute exactly when $r$ divides $g$.
The smallest admissible quotient $g/r$ determines how far the proof
must count in that class. If there is no such quotient the contribution
is zero. [Density](PeriodicDirichlet/Density.lean) proves the identity
for the Möbius sum in the paper. [Cutoffs](PeriodicDirichlet/Cutoffs.lean)
identifies the minimum and proves equality of the two formulas for
the final coefficient. The statement uses the paper's sum and minimum.

### Repeated values and common exponents

Subtracting a constant from the series raises the degree bound for the
polynomial in the Mellin argument from $D-1$ to $D$. This bounds the
multiplicity of each value at integer exponents. For fixed coefficients
the proof also shows that the values are eventually strictly monotone
along consecutive integers. Since the scale in the theorem tends to
infinity, a bounded loss preserves the leading constant.

For simultaneous detection, let $r>0$ be the dimension of the rational
subspace and let $M>0$ be a common lower bound for the number of
irrational indices. Each selected exponent lowers the dimension of
the remaining common kernel. At most $r$ choices suffice for one set.
Repeating gives $\lceil M/r\rceil$ disjoint sets. The exponent within
a set can depend on the profile.

The integer bounds are the results checked here. The real-variable
zero-counting argument and the illustrative character substitutions
have no separate targets.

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
