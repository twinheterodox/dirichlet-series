# A sharp uncertainty principle for Möbius inversion

[Paper on Hexagon](https://hexagonmath.org/2612.08612v1) · [Statements](MobiusGapChallenge.lean) · [Support bounds](MobiusGap/Bounds.lean) · [Density bounds](MobiusGap/DensityResults.lean) · [Sources](../sources/README.md)

How sparse can a function and its Möbius transform both be? Let *f* be the divisor sum of *g*, where *g* first takes a nonzero value at *a*. Count the positive integers up to *x* where each function is nonzero. Compare the counts with *x* divided by positive powers α and β of log *x*. The leading constant statements below concern α + β = 1.

**At the boundary α + β = 1, neither count can improve to little o while the other still meets its bound.** Even if we allow an error tending to zero in the leading constants, their product must strictly exceed 6 sin(πα)/(π³a²). Lean proves both obstructions as stated, for arbitrary complex values.

The remaining eight statements are conditional reductions. Each uses one of the two literature results described below. All names belong to `MobiusGap`.

| Lean name | Paper | Conclusion | Extra input |
| --- | --- | --- | --- |
| `exponentCriterion` | Theorem 1 | A nonzero pair can meet the two big O bounds exactly when α + β ≤ 1. | Mean |
| `endpointObstruction` | Theorem 1, endpoint | At α + β = 1 neither bound can be little o while the other stays big O. | None |
| `commonExponent` | Theorem 1, common exponent | The same positive exponent works on both sides exactly up to and including 1/2. | Mean |
| `strictObstruction` | Theorem 2, necessity | Even upper limits U and V must satisfy UV > 6 sin(πα)/(π³a²), where a is the first nonzero index. | None |
| `constantCriterion` | Theorem 2 | At each a ≥ 1, the strict product inequality is necessary and sufficient for the two eventual bounds. | Mean |
| `commonConstant` | Theorem 2, common constant | For a = 1 and both exponents 1/2 the common constant must exceed √(6/π³), and every larger value works. | Mean |
| `normalizedDensity` | Theorem 7, normalization | The squarefree normalization Δν is positive, the output densities exist and the set of costs is nonempty and bounded below. | Density |
| `densityApproximation` | Theorem 7, finite bounds | For each integer T ≥ 2 the prime minima are attained and 1 ≤ B(T) ≤ Cν/Δν ≤ exp(4/T) B(T). | Density |
| `densityLimit` | Theorem 7, limit | The products B(T) converge to Cν/Δν. | Density |
| `inverseInvariant` | Theorem 7, inversion | The Dirichlet inverse exists and preserves the normalization, the finite products and the optimal constant. | Density |

## The two external inputs

**Mean.** [Moree, Theorem 1 and the constant on p. 162](https://pure.mpg.de/pubman/item/item_3121198_3/component/file_3121199/Moree_counting%2Bnumbers_oa_2013.pdf#page=2) gives the form of the mean value theorem used here. `MultiplicativeMean` takes the case of a normalized multiplicative support whose count of primes below each integer *N* differs from δ times the full prime count by a bounded amount, with 0 < δ < 1. This stronger discrepancy condition implies Moree’s condition B by the prime number theorem with logarithmic saving. For each prime *p*, sum $1/p^i$ over all exponents *i* where the function is nonzero at $p^i$, starting with *i* = 0. Multiply this sum by $(1-1/p)^\delta$. The hypothesis says that the products of these factors converge to some *b* > 0 and the support count, multiplied by $(\log x)^{1-\delta}/x$, tends to *b*/Γ(δ). This replaces the paper’s counting arguments for existence.

**Density.** [Sanna, Lemma 2.4 and (4), p. 5](https://arxiv.org/pdf/1303.5617v1#page=5) gives `SannaDensity`. For a normalized multiplicative function the support has natural density given by the limit of the products of the same local sums multiplied by 1 − 1/*p*. The density is positive exactly when the primes outside the support have summable reciprocals.

Neither input is proved here. Each appears in the relevant theorem signatures. No input assumes the support tradeoff, the construction of a pair, the local optimization or the sharp global bound.

## Reading the proofs

[Grouping](MobiusGap/Grouping.lean) passes from *f*(*an*) to a divisor sum with first index one. The [weighted subset argument](MobiusGap/Boolean.lean) controls squarefree indices. [Strict](MobiusGap/Strict.lean) uses a second family of terms to obtain a strict gain. [Necessary](MobiusGap/Necessary.lean) converts that gain into the leading constant inequality. The definition `Upper` allows every larger constant eventually, while `Bound` requires the given constant itself.

For existence, [Split](MobiusGap/Split.lean) rounds the desired number of selected primes after each step. [Tuning](MobiusGap/Tuning.lean) changes finitely many choices to fit both prescribed constants. [Dilation](MobiusGap/Dilation.lean) restores the first index *a*.

For Theorem 7, fix a normalized multiplicative kernel ν of positive support density. The constant Cν is the infimum of the output support density times the input support reciprocal sum over normalized multiplicative inputs with finite such sum. Δν is the density of the squarefree part of the kernel’s support. [Local](MobiusGap/Local.lean) minimizes the product of the two truncated reciprocal sums divided by the forced contribution at degrees zero and one. The sequences in the minimum have initial value one. Only the first ⌊2 log T / log p⌋ + 1 entries matter. [Candidate](MobiusGap/Candidate.lean) constructs an admissible input from finite choices. [Infimum](MobiusGap/Infimum.lean) bounds the global infimum, and [Inverse](MobiusGap/Inverse.lean) exchanges the local sequences under inversion.

## Scope

This selection covers the advertised claims in Theorems 1, 2 and 7 at the strengths indicated in the table. It excludes separate statements of the finite cutoff and equality results, the general convolution bound and its density consequence, the special kernels and their minimizers, and the nowhere-zero case. The local minima are mathematical existence results. The code contains no general linear equation solver. The numerical examples and [finite checks](../checks/README.md) are separate.

## Checking the proofs

From this directory with Lean 4.36.0, the pinned dependencies, leanexport and Comparator available, run

```sh
lake exe cache get
lake --wfail build MobiusGapSolution
sh compare.sh
```

The script exports the independent statements and the solution and compares the ten declarations in [comparator.json](comparator.json). Only the statement module contains proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [formalization.yaml](formalization.yaml) for source attribution, the use of AI and the correspondence to the paper.
