# At least one of β(4), β(6), …, β(32) is irrational

[Hexagon 2611.00346v1](https://hexagonmath.org/2611.00346v1) · [Paper](../output/pdf/fifteen-beta-values.pdf) · [Challenge](FifteenBetaChallenge.lean) · [Solution](FifteenBetaSolution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

Theorem 1.1 asserts that at least one of these fifteen values is irrational.
The [statement](FifteenBetaChallenge.lean) defines the Dirichlet beta function
directly by its alternating series. The conclusion is existential.

```lean
theorem FifteenBeta.four_to_thirty_two :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 16 ∧ Irrational (PoweredBeta.beta (2*j))
```

## Proof

The [family](FifteenBeta/Family.lean) has 31 blocks with offsets from
0 to 30/96 in steps of 1/96. The proof builds its linear forms from
divided derivatives on the odd grid. It reuses the
[powered kernel construction](../../powered-beta-kernels/lean/) and adapts
[Shawn Krisman’s Lean estimates](../../krisman-beta/lean/) to this family.

- The [arithmetic proof](FifteenBeta/Arithmetic.lean) controls denominators.
  The [prime dilation](FifteenBeta/PrimeLaw.lean) uses primes congruent to 1
  modulo 4 and a common unit.
- The [seed check](FifteenBeta/SeedNonzero.lean) multiplies the negative
  divided seed by 61³⁰. The four remaining rows at addresses 77 through 80
  contribute 0, 12, 12 and 0 modulo 61. Their sum is nonzero.
- The [interval certificate](FifteenBeta/CertA/Integral.lean) bounds the
  arithmetic contribution on 1,196 open intervals between 1 and 144.
  The rounded sum is 34,752,457,866 units of 2⁻³². Adding the
  [tail bound](FifteenBeta/CertA/Tail.lean) gives an upper bound of 8.39.
- Combining this bound with the [real estimate](FifteenBeta/Size/PhiNum.lean)
  gives 8.39 + 15 log 2 − 18.83 < −0.04. This suffices for
  [decay](FifteenBeta/Decay.lean). The sharper numerical estimates in the
  manuscript are outside the target.

## Reproduce the check

Check out the full repository so Lake can resolve the sibling packages.
From `fifteen-beta-values/lean` run

```sh
lake exe cache get
sh compare.sh
```

The [script](compare.sh) builds both modules, creates fresh exports with
`leanexport` and runs Comparator. Only the statement template in the
Challenge contains a placeholder. The [configuration](comparator.json)
allows `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](../../LICENSE)
