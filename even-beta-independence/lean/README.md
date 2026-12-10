# Linear independence of even Dirichlet beta values

twinheterodox

Prepared with Codex

This Lean project follows [Hexagon 2611.00044v2](https://hexagonmath.org/2611.00044v2).
Theorem 1 gives a lower bound of `0.21 * sqrt (s / log s)` on the rational
span dimension of `β(2), β(4), …, β(s)` for all sufficiently large even
cutoffs `s`.

## Verification status

[Challenge.lean](Challenge.lean) states Theorem 1 with its published
hypotheses and conclusion. [comparator.json](comparator.json) selects that
statement. The Solution module imports the complete proof of Theorem 1
from the Independence module. [Solution.lean](Solution.lean)
[Independence.lean](EvenBeta/Independence.lean)

The rational-function construction uses a finite counting argument and
an ordinary LCM to bound the exact logarithmic equations. Its bound adds
a bounded term to the logarithmic rate as the pole cutoff increases.
Lean checks that the limiting constant is the same as in the article.
A polynomial determinant specialized to the triangular differential
system gives the weak-rank condition.

| Part of the article | Lean development |
| --- | --- |
| Section 2, weak-rank criterion for a target vector with first entry 1 | [Approximation.lean](EvenBeta/Approximation.lean), [Coordinates.lean](EvenBeta/Coordinates.lean), [Criterion.lean](EvenBeta/Criterion.lean) |
| Section 2, quantitative Laurent construction and its rate | [RationalConstruction.lean](EvenBeta/RationalConstruction.lean), [RationalRate.lean](EvenBeta/RationalRate.lean), [DerivativeLaurent.lean](EvenBeta/DerivativeLaurent.lean) |
| Section 3, analytic continuation of the tails and the integer row identity | [LaplacePhi.lean](EvenBeta/LaplacePhi.lean), [ReflectedTaylor.lean](EvenBeta/ReflectedTaylor.lean), [TailRowIdentity.lean](EvenBeta/TailRowIdentity.lean), [BetaRows.lean](EvenBeta/BetaRows.lean) |
| Section 4, denominator growth and the normalized solution coefficients | [Lcm.lean](EvenBeta/Lcm.lean), [DenominatorRate.lean](EvenBeta/DenominatorRate.lean), [LocalSolution.lean](EvenBeta/LocalSolution.lean) |
| Section 5, coefficient and value bounds | [IntegerRowBounds.lean](EvenBeta/IntegerRowBounds.lean), [RationalTailBound.lean](EvenBeta/RationalTailBound.lean), [TailJetBound.lean](EvenBeta/TailJetBound.lean), [AdmissibleRates.lean](EvenBeta/AdmissibleRates.lean) |
| Section 6, triangular derivative determinant and weak rank | [LiftedRank.lean](EvenBeta/LiftedRank.lean), [LiftedCommonRow.lean](EvenBeta/LiftedCommonRow.lean), [OrdinaryRemainders.lean](EvenBeta/OrdinaryRemainders.lean), [WeakRankConstruction.lean](EvenBeta/WeakRankConstruction.lean) |
| Section 7, limiting rates and the lower bound for arbitrary even cutoffs | [Asymptotics.lean](EvenBeta/Asymptotics.lean), [Independence.lean](EvenBeta/Independence.lean) |

The weak-rank criterion follows [Fischler, Proposition 1](https://doi.org/10.1112/jlms.70535)
in the normalization used here. The formalization develops the counting
construction for the Laurent conditions of Theorem 4 and a determinant
argument specialized to the paper's triangular system for the use of
Theorem 3. The [reference record](../sources/reading-record.json) identifies
the version used for theorem numbering.

## Build

The project pins Lean and Mathlib 4.36.0. It uses the prime number theorem
proved in Mathlib's `Mathlib.NumberTheory.LSeries.WeakPNT` for the
denominator growth rate.

Run `lake exe cache get`, then `lake --wfail build Solution` from this
directory. Run `lake build Challenge` to check the statement file, where
the proof placeholders are intentional. The proof modules import Mathlib
and have no proof placeholders. See [formalization.yaml](formalization.yaml)
for provenance and scope.

Run `lake comparator` to check that the solution proves the same
statement as the challenge and uses only the permitted axioms.
The configuration selects `EvenBeta.even_beta_independence`.
For the [Palomar preflight](https://submit.palomar-registry.org/llms.txt),
use `even-beta-independence/lean` as the project path and
`even-beta-independence/lean/comparator.json` as the configuration path.

The Lean code is licensed under the repository's [Apache License 2.0](../../LICENSE).
