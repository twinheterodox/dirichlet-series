# Even Dirichlet beta values and odd zeta values from paths between −1 and i

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/beta-zeta-ordinary-endpoints.pdf) · [LaTeX source](paper/beta-zeta-ordinary-endpoints.tex) · [Inputs and reading scope](sources/README.md)

[Goel proved](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental) that $\pi$, $\log 2$, the even Dirichlet beta values and the odd zeta values are jointly algebraically independent. He deduced this from his general theorem on periods of mixed Tate motives over number fields.

Our purpose is to give a different proof of this special case of Goel's Theorem 1.1. We use paths from $-1$ to $i$ at every index. The difference between the polylogarithm at $i$ and at $-1$ gives Catalan's constant at index two and Apéry's constant at index three. Our proof of **Theorem 1** uses the comparison and orbit results in Section 3 and bypasses Goel's general theorem on generators.

At index $k$ we need just $k$ paths. At index two, combining a clockwise quarter turn and a counterclockwise three-quarter turn with weights $3/4$ and $1/4$ cancels the linear winding term. The remaining quadratic term lies in a separate line that we can discard.

**Theorem 5** adds OpenAI's approximation theorem for curve periods to the hypotheses of Theorem 1. It gives irrationality exponent two for every nonconstant rational function of distinct entries with real algebraic coefficients, including $G/\zeta(3)$.

**Theorem 4** gives the same exponent for Catalan's constant $G$ alone using just OpenAI's Catalan irrationality theorem and its approximation theorem. This proof is independent of Theorem 1.

## Verification

An independent AI reviewer checked the mathematics and exposition of the December 13 draft using $k+1$ paths and found no gap assuming the cited theorems. The shorter interpolation and Theorem 5 came after that review. The [published Lean Comparator statements](https://github.com/openai/math/blob/main/lean/docs/382.md#scope) cover the approximation theorem. The general period orbit bound used for Theorem 1 lies outside their scope.

## Lean

[Hexagon 2612.01661v1](https://hexagonmath.org/2612.01661v1) · [Pinned Lean proof](https://github.com/twinheterodox/dirichlet-series/blob/650f263067db404c08e2db32cda9afde1951de12/beta-zeta-ordinary-endpoints/lean/README.md) · [Statements](lean/OrdinaryChallenge.lean)

Lean checks the deductions in Theorems 1, 4 and 5 under the hypotheses listed in the [proof guide](lean/README.md). It proves the winding identities, the word calculation, the exclusion of rational Tate multiples and membership in the field of curve periods. The proof for Catalan's constant uses only its irrationality and the curve-period approximation theorem.

## Reproduction

From this directory, with Python 3, pdfLaTeX, `pdfinfo` and mpmath installed, run

```sh
python3 -B tools/build_paper.py
python3 -B checks/verify.py
```

The build writes the reader PDF and the [build record](paper/build-record.json). The [finite checks](checks/README.md) test the formulas and normalizations. They do not certify any transcendence or irrationality statement.

Project-owned files are distributed under the [Apache License, Version 2.0](../LICENSE). Linked third-party materials retain their own terms.
