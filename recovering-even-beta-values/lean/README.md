# Recovering windows of even Dirichlet beta values by a Sylvester matrix

[Hexagon 2612.01853v1](https://hexagonmath.org/2612.01853v1) · [Paper](../output/pdf/recovering-even-beta-values.pdf) · [Statements](BetaRecoveryChallenge.lean) · [Proofs](BetaRecovery.lean) · [Metadata](formalization.yaml)

Lean proves invertibility of the scaled Sylvester system and recovers fifty consecutive even beta values, including Catalan’s constant in the first window, from the affine identities. It also checks the shifted system of size fifty-one.

## Scope

The coefficients of the kernel and its square enter through rational polynomials of prescribed degrees. Coprimality, the affine evaluations and the nonzero constant coefficient for the shifted system are explicit inputs. The partial fractions, finite seed checks, prime dilation and transcendence results remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`first_rows`](BetaRecovery.lean#L31) | Section 3, first block of shifted coefficient rows |
| [`second_rows`](BetaRecovery.lean#L36) | Section 3, second block of shifted coefficient rows |
| [`shifted_coprime`](BetaRecovery.lean#L41) | Section 3, coprimality after multiplication by X |
| [`invertible`](BetaRecovery.lean#L46) | Section 3, nonzero resultant and invertible scaled matrix |
| [`inverse_affine`](BetaRecovery.lean#L56) | Section 3, inversion of a rational affine system over the reals |
| [`fifty`](BetaRecovery.lean#L70) | Section 3, recovery of fifty consecutive even beta values given the evaluations |
| [`catalan`](BetaRecovery.lean#L76) | Section 3, the first coordinate and Catalan’s constant |
| [`shifted_window`](BetaRecovery.lean#L83) | Section 3, recovery of the original fifty-one values with the extra shift |
| [`alternating_telescoping`](BetaRecovery.lean#L91) | Section 4, finite alternating telescope |
| [`odd_poles`](BetaRecovery.lean#L101) | Section 2, vanishing of odd coefficients by reflection |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build BetaRecoverySolution
lake build BetaRecoveryChallenge
sh compare.sh
```

The [Solution](BetaRecoverySolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
