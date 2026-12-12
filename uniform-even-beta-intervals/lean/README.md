# Uniform intervals for irrational even beta values

[twinheterodox, Hexagon 2611.00605v1](https://hexagonmath.org/2611.00605v1) ·
[Paper](../output/pdf/uniform-even-beta-intervals.pdf) ·
[Statements](UniformBetaChallenge.lean) · [Proofs](UniformBeta.lean)

The Lean 4.36.0 project proves Theorems 1.1 and 1.2. In each statement the
index $s$ is even and $\beta(s)$ is irrational.

| Result | Range of the index | Lean theorem |
| --- | --- | --- |
| Theorem 1.1, every integer $q\ge 1$ | $2q+2\le s\le 2\lfloor 33q/2\rfloor$ | `all_intervals` |
| Theorem 1.2, odd $m$ | $m+1\le s\le (299/20)m+C$ for an absolute $C$ | `asymptotic_interval` |
| Theorem 1.2, odd $m\ge 4{,}000{,}000{,}001$ | $m+1\le s<15m$ | `effective_interval` |

## Proof

The [criterion](UniformBeta/Criterion.lean) uses power $a$ and derivative
order $2r$ with $a\le r$ and $8r\le 9a$. A nonzero seed gives an index
from $2r+2$ through $31a+2r$. The
[arithmetic estimate](UniformBeta/Rate.lean) uses a
[finite partition](UniformBeta/Integral.lean) to give the upper bound
8.18 needed in the [decay proof](UniformBeta/Decay.lean).

The interval argument uses one prime. The [seed calculation](UniformBeta/Seed.lean)
reduces to 28 terms modulo 67. The [Frobenius identity](UniformBeta/Scale.lean)
preserves their sum when both parameters are multiplied by 67. Each
successful pair therefore supplies infinitely many intervals.

- The [coefficient algorithm](UniformBeta/Numeric.lean) packs the
  coefficients into blocks of 1,792 bits. The [size bounds](UniformBeta/Pack.lean)
  exclude carries between blocks. [Coefficient extraction](UniformBeta/Sections.lean)
  and [induction on the digits](UniformBeta/Cartier.lean) justify the algorithm.
- [Conversion](UniformBeta/Conversion.lean) identifies each computed
  residue with its contribution. The [certificate](UniformBeta/Certified.lean)
  combines the 28 terms and uses the [435 checks](UniformBeta/Checked.lean).
- The [tables](UniformBeta/Tables.lean) give 43 pairs for the initial
  range and 392 for a band from 300 through 20,100. The
  [cover argument](UniformBeta/Cover.lean) scales the band by powers
  of 67 and supplies both endpoint bounds.

The formalization proves the interval results by this alternative
argument. It leaves the paper's separate gap theorems about successful
powers unformalized.

## Reproduce the check

Check out the entire repository so that Lake can find its sibling
packages. From `uniform-even-beta-intervals/lean` run

```sh
lake exe cache get
sh compare.sh
```

The [script](compare.sh) builds the Challenge and Solution, exports them
with `leanexport` and runs Comparator. Only the Challenge contains proof
placeholders. The [configuration](comparator.json) permits `propext`,
`Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
