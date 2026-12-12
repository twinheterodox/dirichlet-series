# Irrational even beta values from powered hypergeometric kernels

[Hexagon 2611.00336v1](https://hexagonmath.org/2611.00336v1) · [Paper](../output/pdf/powered-beta-kernels.pdf) · [Challenge](Challenge.lean) · [Solution](Solution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

The formalization treats the two intervals separately. It proves the
existence of an irrational value in each interval. They may have a common
irrational member.

| Paper | Declaration in `PoweredBeta` | Conclusion |
| --- | --- | --- |
| Theorem 1, first claim | `six_to_seventy_four` | Some β(2j) is irrational for 3 ≤ j ≤ 37. |
| Theorem 1, second claim | `eight_to_one_hundred_ten` | Some β(2j) is irrational for 4 ≤ j ≤ 55. |
| Corollary 7 | `power_criterion` | For q ≥ 1 with nonzero trimmed seed, some β(2j) is irrational for q + 1 ≤ j ≤ ⌊37q/2⌋. |
| Section 5 | `seed_cases` | The seeds for q = 1, 2, 3 are nonzero. |

## Proof

The [coordinate identity](PoweredBeta/Coordinates.lean) and [local coefficient formula](PoweredBeta/Bridge.lean)
relate the odd grid to the half-integral poles of Krisman’s kernel.
The [arithmetic argument](PoweredBeta/Arithmetic.lean) and
[decay proof](PoweredBeta/Decay.lean) work for any fixed positive power.
The proof divides the derivative by (2q)! and compensates for the coordinate change
in the multiplier. It uses the [port of Krisman’s estimates](../../krisman-beta/lean/)
and a shared [beta library](../../beta-common/lean/).

The [prime-dilation argument](PoweredBeta/PrimeLaw.lean) uses primes
congruent to 1 modulo 4 and a common unit. These suffice for the irrationality
contradiction. The stronger signed congruence for every sufficiently large
odd prime in Proposition 6 is outside the formal targets.

### Arithmetic bound

The [interval certificate](PoweredBeta/Bound/Integral.lean) covers 3,098 open
intervals between 1 and 320. Lean checks the [upper bounds](PoweredBeta/Bound/Envelope.lean)
and their rounded sum of 1,081,434,470,403 units of 2⁻³⁶. Adding the
[tail estimate](PoweredBeta/Bound/Tail.lean) gives an upper bound of 15.89.
This is enough for decay since 15.89 + 20 log 2 − 29.76 < −0.006.
The proof does not require the sharper numerical bound in the manuscript.

### Checking the seeds

The finite proof uses an alternative to the paper’s tests at 10007 and
10009. Multiply the negative of the divided seed by 269^(46q).
The [order bounds](PoweredBeta/SeedOrder.lean) and
[harmonic estimates](PoweredBeta/SeedSmall.lean) leave only the poles at
addresses 371, 372, 377 and 378 modulo 269. At these poles the only
singular harmonic term has index 134. For each proposed Taylor polynomial,
[the checker](PoweredBeta/SeedVerify.lean) multiplies it by the normalized
denominator and compares all coefficients below order 35q with the normalized numerator.
Lean checks the [factor data](PoweredBeta/SeedData.lean) and
[coefficient lists](PoweredBeta/SeedCases.lean) by kernel reduction.

| q | 371 | 372 | 377 | 378 | Sum modulo 269 |
| --- | --- | --- | --- | --- | --- |
| 1 | 207 | 197 | 197 | 207 | 1 |
| 2 | 53 | 78 | 78 | 53 | 262 |
| 3 | 55 | 240 | 240 | 55 | 52 |

The [three nonzero sums](PoweredBeta/SeedNonzero.lean) prove nonvanishing.
The general criterion retains its seed hypothesis for other powers.

## Reproduce the check

Check out the full repository, including the sibling packages. From
`powered-beta-kernels/lean` run

```sh
lake exe cache get
sh compare.sh
```

The first build includes the full arithmetic certificate and can take
hours. The [script](compare.sh) builds both modules and creates fresh
exports with `leanexport` so that Comparator can check a project with
sibling packages. The [configuration](comparator.json) permits only
`propext`, `Classical.choice` and `Quot.sound`. The four statement
placeholders are confined to the Challenge.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
