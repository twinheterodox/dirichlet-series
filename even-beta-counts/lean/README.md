# Explicit lower bounds for the number of irrational even beta values

twinheterodox

Prepared with Codex

This project formalizes the main bounds in [Hexagon 2611.00139v1](https://hexagonmath.org/2611.00139v1).
For even $s$, let $I(s)$ count the indices $1 \le j \le s/2$ for which
$\beta(2j)$ is irrational. The main theorem gives

$$
I(s) \ge \left\lfloor \pi\sqrt{2/135}\,\sqrt{s/\log s} \right\rfloor
\qquad (s \ge 160,\ s\text{ even}).
$$

The proof also removes the floor for even $s \ge 42170$ and proves the
nine sharper bounds, beginning with $I(160) \ge 2$ and $I(364) \ge 3$.

## Statements and proofs

[Basic.lean](EvenBetaCounts/Basic.lean) defines the alternating beta series,
the count, the bound and the endpoints. [Challenge.lean](Challenge.lean)
states the four targets. [Solution.lean](Solution.lean) proves them.

| Paper | Declaration in `EvenBetaCounts` |
| --- | --- |
| Theorem 1.1 | `even_beta_irrational_count` |
| Theorem 1.2, uniform endpoint for every positive count | `even_beta_family_count` |
| Theorem 1.2, sharper cutoffs for counts 2 through 10 | `even_beta_sharper_counts` |
| Section 9, unrounded bound | `even_beta_unrounded_count` |

[Proof.lean](EvenBetaCounts/Proof.lean) constructs the linear forms used in
the [counting argument](EvenBetaCounts/Reduction.lean). The
[midpoint integral](EvenBetaCounts/MidpointWeight.lean) identifies the rational
row constants with the entries of a weighted Gram matrix.
[GramRows.lean](EvenBetaCounts/GramRows.lean) uses that matrix to choose one
integer multiplier for all indices.

For nonvanishing it suffices to dilate the seed at index one along an unbounded
sequence of primes. Taking $p \equiv 1 \pmod{4B!}$ fixes each reduced fraction
class and the signs of the odd grid terms. [DilationPoles.lean](EvenBetaCounts/DilationPoles.lean)
and [DilationRows.lean](EvenBetaCounts/DilationRows.lean) prove the resulting
congruences up to a common unit. The paper gives a more general dilation
formula for every fixed positive odd starting index and all sufficiently large
primes. The four count statements use their original hypotheses and constants.

## Reproduce the verification

Use Lean and Mathlib 4.36.0, pinned by [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json). From this directory run

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake comparator
```

The four proof placeholders in the Challenge supply the statements for
comparison. The Solution and its imports contain complete proofs.
[comparator.json](comparator.json) permits only `propext`, `Classical.choice`
and `Quot.sound`. [formalization.yaml](formalization.yaml) records the scope,
proof method and checks. For Palomar, the project path is `even-beta-counts/lean`
and the configuration path is `even-beta-counts/lean/comparator.json`.

The Lean sources are covered by the repository's [Apache License 2.0](../../LICENSE).
