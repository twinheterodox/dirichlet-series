# Irrational values of Dirichlet series with periodic coefficients

twinheterodox · 18 November 2026

For each nonzero rational-valued periodic function, the paper counts the even and odd exponents at which its Dirichlet series takes an irrational value. Up to a cutoff $s$, each count has a lower bound of order $\sqrt{s\log\log s/\log s}$, uniformly over all choices of coefficients of a fixed period $D$. If the parity of the exponent matches the symmetry of the coefficients, all nonzero values at distinct exponents are linearly independent over the algebraic numbers, and at most $D-1$ exponents give zero. [Read the paper (PDF)](output/pdf/periodic-dirichlet-values.pdf)

The main theorem is on page 1. The worked example modulo five on page 5 shows how two grid weights can cancel one exponent while still forcing a nonzero determinant. [LaTeX source](paper/periodic-dirichlet-values.tex) · [Mathematical references](sources/README.md) · [Audit and review scope](review/verification.txt)

## Lean

The [Lean 4 formalization](https://github.com/twinheterodox/dirichlet-series/blob/9d53142c95c76b32ad5c61dd8a071a91cb1dc6db/periodic-dirichlet-values/lean/README.md) proves Theorem 1.1, the sharper bound for prescribed support and simultaneous detection for rational subspaces. It also bounds the number of times a value can repeat at integer exponents. For a fixed nonzero profile only finitely many initial exponents need to be discarded to make all remaining values distinct. [Statements](lean/PeriodicDirichletChallenge.lean) · [Verification instructions](lean/README.md#verification)

## Reproduce the paper and checks

From this paper’s directory, run the following with Python 3.9 or later and pdfLaTeX. The last check also requires SymPy and mpmath.

```sh
python3 tools/build_paper.py
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
python3 checks/grid_checks.py
python3 checks/kernel_checks.py
python3 checks/profile_checks.py
```

The expected output of each program is in the corresponding `*-results.txt` file. [Check programs and results](checks/) · [Build and verification details](README.txt)

The manuscript and explanatory text are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is distributed under [Apache-2.0](LICENSE).
