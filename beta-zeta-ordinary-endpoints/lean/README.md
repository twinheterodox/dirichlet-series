# Even Dirichlet beta values and odd zeta values from paths between −1 and i

**twinheterodox**

[Hexagon 2612.01661v1](https://hexagonmath.org/2612.01661v1) · [Manuscript](../output/pdf/beta-zeta-ordinary-endpoints.pdf) · [Lean statements](OrdinaryChallenge.lean) · [Sources](../sources/README.md)

The [eleven targets](comparator.json) include the conditional conclusions of Theorems 1, 4 and 5. The series, winding identities, nonsplitting test and membership in the field of curve periods are proved without the external hypotheses. The proof uses Lean and Mathlib 4.36.0.

## Results and assumptions

| Declaration in `Ordinary` | Conclusion | Hypotheses beyond Mathlib |
| --- | --- | --- |
| [`independent`](Ordinary/Independence.lean) | Algebraic independence over the complex algebraic numbers of $\pi,\log 2,\beta(2),\zeta(3),\beta(4),\ldots$ | `SectionThree` |
| [`catalan`](Ordinary/Exponent.lean) | $\mu(\beta(2))=2$ | Irrationality of $\beta(2)$ and `Approximation` |
| [`rational`](Ordinary/Exponent.lean) | A nonconstant rational function of any finite tuple of distinct entries with real algebraic coefficients has nonzero denominator, transcendental value and exponent two | `SectionThree` and `Approximation` |
| [`ratio`](Ordinary/Exponent.lean) | $\beta(2)/\zeta(3)$ is transcendental and has exponent two | `SectionThree` and `Approximation` |

[`SectionThree`](Ordinary/Arithmetic.lean) states the realization and orbit input in the form used for a finite list of consecutive indices. Given the comparison data, it supplies a triangular arithmetic image over the algebraic closure of the 2-adic field, with a surjective torus projection and vector kernel. At weight one a splitting would force a fixed power of two to be divisible by every power of two. At higher weights it would imply a rational Tate multiple. The orbit bound gives transcendence degree at least one plus the dimension of the kernel. Constructing the mixed Tate objects, proving the realization and Kummer comparisons, and establishing the external orbit theorem are outside this formalization.

[`Approximation`](Ordinary/Curve.lean) is the sharp approximation theorem for irrational real curve periods. The definitions follow the [published curve-period statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodApproximation.lean). Both this result and the cited irrationality of Catalan's constant enter as hypotheses. The proof of `catalan` needs no arithmetic image or orbit bound.

## Proof guide

1. [Data](Ordinary/Data.lean), [Analytic](Ordinary/Analytic.lean), [Path](Ordinary/Path.lean) and [Integrals](Ordinary/Integrals.lean) use a smooth path with the prescribed winding. Its logarithmic lift is $t(t-1+2\pi i(m-1/4))$. The proof integrates directly along this path, including the endpoint limits. Index $n$ denotes order $k=n+1$.
2. [Winding](Ordinary/Winding.lean) proves `winding` with $k$ interpolation nodes and `minimal` for rational polynomial reproduction on arbitrary integer nodes. [Quotient](Ordinary/Quotient.lean) proves `extension`, the coefficient calculation in Lemma 3. It checks stability and the projected action on the empty word and $a^{k-1}b$ using the pure and mixed word coordinates.
3. [Series](Ordinary/Series.lean) proves `parity` by splitting the defining series. [Euler](Ordinary/Euler.lean) evaluates the complementary components using Fourier series. [Fields](Ordinary/Fields.lean) proves `nonsplit`, the exclusion of rational Tate multiples.
4. [Arithmetic](Ordinary/Arithmetic.lean) shows that a missing coordinate forces a splitting. [Rank](Ordinary/Rank.lean) isolates each coordinate by a polynomial in the diagonal action and proves that the kernel is the whole vector space. [Independence](Ordinary/Independence.lean) proves `fields_eq` and deduces independence of the infinite family from the finite bounds.
5. [Curve](Ordinary/Curve.lean) and [Regular](Ordinary/Regular.lean) realize the punctured line by inverting $X(1-X)$. They check smoothness, rank one of the differentials, regular forms, differentiability and algebraic endpoints. [Exponent](Ordinary/Exponent.lean) proves `entry_period` for every entry and deduces the exponent results. For a quotient $A/B$, nonconstancy means $B\ne0$ and $A\ne cB$ for every real algebraic $c$.

## Reproduction

Run from this directory with the [pinned toolchain](lean-toolchain) and [dependencies](lake-manifest.json).

```sh
lake exe cache get
lake --wfail build Ordinary OrdinarySolution
./compare.sh
```

The last command requires LeanExport and Comparator. It exports the [Challenge](OrdinaryChallenge.lean) and [Solution](OrdinarySolution.lean) separately. Only the Challenge has placeholders. Each proof uses only propositional extensionality, classical choice and quotient soundness. The [formalization metadata](formalization.yaml) records scope, sources and provenance.
