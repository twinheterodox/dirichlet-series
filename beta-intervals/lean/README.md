# Two shorter intervals of even Dirichlet beta values

[Hexagon 2611.00601v1](https://hexagonmath.org/2611.00601v1) · [Paper](../output/pdf/beta-intervals.pdf) · [Challenge](BetaIntervalsChallenge.lean) · [Solution](BetaIntervals.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

Both parts of Theorem 1 assert the existence of an irrational value.
The two lists overlap, so one value could witness both conclusions.
The [independent statement](BetaIntervalsChallenge.lean) defines the
Dirichlet beta function by its alternating series.

| Even indices | Lean theorem | Power |
| --- | --- | --- |
| 6 through 66 | `BetaIntervals.six_to_sixty_six` | 2 |
| 8 through 98 | `BetaIntervals.eight_to_ninety_eight` | 3 |

## Proof

The [two applications](BetaIntervals.lean) reuse the
[fifteen-value criterion](../../fifteen-beta-values/lean/FifteenBeta/PrimeLaw.lean)
and its [decay estimates](../../fifteen-beta-values/lean/FifteenBeta/Decay.lean).
At power $q$ the possible indices are $2j$ with
$q+1\le j\le\lfloor 33q/2\rfloor$.

The new step proves nonvanishing at powers 2 and 3. The certificate uses
the prime 67. After multiplication by $67^{24q}$, the only addresses
that can contribute to the negative divided seed modulo 67 are 68
through 95. The unique odd harmonic denominator divisible by 67 in each
of these rows occurs at index 33 and has negative sign.

- [Valuation bounds](BetaIntervals/SeedOrder.lean) and the
  [remaining rows](BetaIntervals/SeedSmall.lean) justify the truncation.
- The [coefficient check](BetaIntervals/SeedVerify.lean) verifies the
  proposed Taylor coefficients by truncated polynomial multiplication.
  The [evaluation](BetaIntervals/SeedEval.lean) includes the harmonic sign.
- The [sum](BetaIntervals/SeedNonzero.lean) of the 28 representatives is
  898 at power 2 and 616 at power 3. The residues are 27 and 13,
  respectively. Both are nonzero modulo 67.

## Reproduce the check

Check out the full repository to include the sibling Lake packages.
From `beta-intervals/lean` run

```sh
lake exe cache get
sh compare.sh
```

The [script](compare.sh) builds the Challenge and Solution, exports both
with `leanexport` and runs Comparator. Only the Challenge contains proof
placeholders. The [configuration](comparator.json) allows `propext`,
`Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
