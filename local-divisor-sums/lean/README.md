# Matching divisor counts before and after sampling

[Paper](https://hexagonmath.org/2612.11234v1) · [Statement](CountsChallenge.lean) · [Proof](Counts/Main.lean) · [Metadata](formalization.yaml)

Lean proves the simultaneous existence assertion in the abstract. The single theorem `Counts.matching_divisor_counts` gives **one table** and **one fixed set**. No set gives the table at every positive integer. For each individual positive integer, however, one can meet even the most demanding test at that integer.

For a set $A$ of positive integers, the count at $u$ is the number of positive divisors of $u$ that belong to $A$. Draw $n$ uniformly from the integers in $(X,2X]$, with real $X$ tending to infinity. Each test includes the preceding rows.

| Required rows | Limit for the fixed set | Limit of the optimum before the draw |
| --- | ---: | ---: |
| $n$ | $1$ | $1$ |
| Also $n/p$ for each prime divisor $p$ | $1/e$ | $1/e$ |
| Also $n/(pq)$ for distinct prime divisors $p,q$ | $0$ | $0$ |

The optimum allows a new set at each scale. After seeing $n$, one set can match the third test simultaneously at all $n+j$ for $0\le j\le\lfloor\sqrt{\log X}\rfloor$ with probability tending to one. Every match is exact. No unproved mathematical input is required.

## Reading the proof

1. [Divisor counts and tests](Counts/Definitions.lean) and [real sampling scales](Counts/Sample.lean) define the statement. The table has natural values. The fixed set consists of positive integers with an even number of prime factors counted with multiplicity. [Flip](Counts/Flip.lean) adds a signed correction to its count. [Window](Counts/Window.lean) proves that conversion to a natural number preserves the value at every positive row.
2. [Interpolation](Counts/Interpolate.lean) constructs small families of divisors whose membership changes affect just one requested count. For a window of width $W$, if every requested row exceeds $W^2$, all changed divisors can be taken larger than $W$. Such a divisor cannot divide two different integers in the window. [After](Counts/After.lean) bounds the exceptional probability by counting prime factorizations that leave a small quotient.
3. [Prediction](Counts/Predict.lean) uses $H$ possible corrections spaced $H+1$ apart. For rows up to $kH$, knowing membership below $k$ leaves at most $H$ divisors undecided. Thus each prefix of a set can match at most one option at each row. Weighting prefixes exponentially in their past successes gives a [sequence](Counts/Unpredictable.lean) with at most $3(\lfloor N/H\rfloor+1)$ matches through $N$, uniformly over sets.
4. [Nested periodic sets](Counts/Nested.lean) start at density $53/144$ and decrease towards $1/e$. Division by a prime above three preserves membership when the division is exact. Each member can leave the set by division by two or three. Outside it, a [residue class](Counts/Layer.lean) of low frequency is usually reachable by one more prime division.
5. [Fixed](Counts/Fixed.lean) places the corrections on these sparse classes when enough prime factors are available. [Obstruction](Counts/Obstruction.lean) shows that successes outside the periodic set at depth one, and anywhere at depth two, force an exceptional event. [Before](Counts/Before.lean) gives bounds uniform over the advance choice. [Limits](Counts/Limits.lean) takes the limits, accounting for the endpoints of the real sampling interval. [Main](Counts/Main.lean) rules out a global match and combines all conclusions.

## Scope and provenance

This is a different construction of a table witnessing the abstract. The proof does not identify it with the table in Theorem 1. The stronger results on lists, allowed errors, arbitrary prime powers, multiple starting points, the joint Poisson law, the dyadic sum, longer windows and growing depth lie outside this formalization. It makes no claim to cover the entire paper or to resolve Erdős Problem 257.

The files Average, PrimeMean, Supply and Miss adapt the finite counting and prime selection arguments in Average, PrimeMean, Mass and Miss from [Binary digits and integer carries in Mersenne subsums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/2651d7943fc077c828f532efdeff18499d339cd5/mersenne-digits-and-carries/lean/Carries), by twinheterodox under Apache 2.0. The [manuscript checks](../checks/README.md) are separate finite examples.

## Reproduction

With Lean and Mathlib 4.36.0, the dependencies in the Lake manifest, LeanExport and Comparator on the path, run the following commands from this directory.

```sh
lake --wfail build CountsSolution
printf 'import CountsSolution\n#print axioms Counts.matching_divisor_counts\n' | lake env lean --stdin
sh compare.sh
```

The [challenge](CountsChallenge.lean) imports only Mathlib and contains the sole statement placeholder. The [solution](CountsSolution.lean) imports the proof. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The release checks include Lean, con-ron and nanoda and an independent replay of the same two exports.
