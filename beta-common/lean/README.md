# Shared lemmas for Dirichlet beta values

This Lean 4 library separates the counting argument from the construction
of the linear forms in a particular paper. The main result,
[`count_of_countForms`](BetaCommon/Reduction.lean), takes a finite set of
half-indices and a family of distinct positive integer bases. Given the
specified arithmetic, decay and nonvanishing hypotheses, it bounds the
number of irrational values on that set.

- [Positive roots](BetaCommon/PositiveRoots.lean) and
  [cancellation](BetaCommon/Cancellation.lean) give the integer coefficients
  used to eliminate a short list of possible irrational values.
- [Partial fractions](BetaCommon/PartialFractions.lean) and
  [local coefficients](BetaCommon/LocalCoefficients.lean) relate a numerator
  identity to the expansion at each pole.
- [Midpoint integrals](BetaCommon/MidpointIntegral.lean) turn a sign argument
  into a nonsingularity test for a rational matrix.
- [Grouped integrality](BetaCommon/GroupedIntegrality.lean) and
  [dilation](BetaCommon/DilationSeries.lean) control denominators and
  reduction modulo primes.
- [Logarithmic products](BetaCommon/LogProducts.lean) and the
  [profile estimate](BetaCommon/Profile.lean) bound growth.

The [shifted-interval formalization](../../shifted-even-beta/lean/) imports
these modules. The earlier [initial-interval project](../../even-beta-counts/lean/)
retains its self-contained verification snapshot.

Build this library with `lake exe cache get` followed by
`lake --wfail build BetaCommon`. The pinned versions of Lean and Mathlib
are both 4.36.0. The repository's [Apache License 2.0](../../LICENSE) applies.
