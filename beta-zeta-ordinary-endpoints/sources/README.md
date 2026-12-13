# Inputs and reading scope

The paper is a deduction from the following inputs. The checks described here concern the statements used and their application. They do not constitute an audit of the source proofs.

## Theorem 1

| Source and edition | Material used |
|---|---|
| [Deligne and Goncharov, arXiv:math/0302267v2](https://arxiv.org/abs/math/0302267v2) | The path and graded realizations in Sections 3–5, the Kummer calculation in Section 5.4, the inertia formulas in Proposition 5.11 and the argument in Proposition 6.6. |
| [Deligne, 2010](https://doi.org/10.1007/s10240-010-0027-6) | The introduction and Corollary 4.12 for the earlier level-four construction with a tangential endpoint. |
| [Goel on noncritical values, v1.03](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental) | Theorem 1.1 and the parity rule for primitive characters. This gives the stronger comparison statement. |
| [Goel on mixed Tate motives, v1.04](https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives) | Theorem 1.1 and Corollary 1.3 supply Goel's route to independence. We bypass his generation theorem (Theorem 1.2). We use Proposition 3.1 and Lemma 3.2 for distinct ordinary points over a number field and Lemmas 4.2 and 4.3 for arithmetic realization in degree one. The proof here treats index one by a valuation. |
| [OpenAI on odd zeta values, December 12 release](https://github.com/openai/math/tree/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026) | Section 3, especially Lemma 3.1 on diagrams and integral extensions. The specific application to rational endpoints in the paper is extended to number fields by Goel. |
| [Friedlander and Suslin](https://www.numdam.org/item/ASENS_2002_4_35_6_773_0/) and [Voevodsky](https://arxiv.org/abs/0805.4430) | The spectral sequence (13.6.1) and comparison in Theorem 6.17, used in the argument of Goel's Lemma 4.3. |
| [OpenAI on monodromy, December 12 release](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026) | Theorem 7.3 and the presentation requirements in Section 8.1. The general period orbit theorem is outside the [published Comparator statements](https://github.com/openai/math/blob/main/lean/docs/382.md). |

## Theorem 4

* [OpenAI on Catalan's constant](https://github.com/openai/math/tree/main/preprints/Catalans-constant-is-irrational-September-24-2026), Theorem 1.1, and the [Lean conclusion](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Catalan/Results/Conclusions.lean).
* [OpenAI's theorem on approximation of curve periods](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean), released December 12, 2026. The declarations used are `curvePeriodField` and `irrationality_exponent`. The curves, forms, piecewise smooth paths and algebraic endpoints in Section 2 meet the stated conditions. No local kernel replay is claimed.
* [Litsey, Hexagon 2612.01200v1](https://hexagonmath.org/2612.01200v1), Theorem 1.1, for a comparison with an earlier upper bound.

## Theorem 5

The new deduction combines Theorem 1 with the same curve-period approximation theorem used for Theorem 4. Algebraic independence rules out both a zero denominator and an algebraic value for any nonconstant rational function of distinct entries with algebraic coefficients. Real coefficients ensure that the resulting element of the field of curve periods is real. The separate irrationality theorem for Catalan's constant is unnecessary here.
