# Irrational values of Dirichlet series with growing period

twinheterodox · 18 November 2026

How many even or odd integers give irrational values of a Dirichlet series when its periodic coefficients can change with the cutoff? For each fixed $0<\eta<1$, the paper gives a lower bound of order $\sqrt{s\log\log s/(D\log(sD))}$ for each parity, simultaneously for all periods $D\le s^{1-\eta}$ and all nonzero rational coefficient profiles of those periods. Theorem 1.1 gives the explicit constants on page 1. [Read the paper (PDF)](output/pdf/growing-period-dirichlet-values.pdf)

For the real and imaginary parts of the quartic character modulo five, Corollary 6.1 improves the previous lower-bound coefficient at even exponents by a factor of $2/\sqrt{3}$. The preceding article treats periodic coefficients at a fixed period. [Fixed-period paper on Hexagon](https://hexagonmath.org/2611.00615v1)

## Lean formalization

The [pinned Lean project](https://github.com/twinheterodox/dirichlet-series/blob/22aa5dbb1d94bd6b348f1f6ad28fe59b00f87b75/growing-period-dirichlet-values/lean/README.md) proves both bounds in Theorem 1.1, equation (1.3) and Corollary 6.1. The [statements](lean/GrowingPeriodChallenge.lean) use one threshold across all the periods in the theorem. See the [verification instructions](lean/README.md#verification) to check them locally.

## Reproduce the paper and its checks

From this paper’s directory, use Python 3.9 or later and a TeX Live installation with pdfLaTeX. Both checkers use the Python standard library.

```sh
python3 tools/build_paper.py
python3 -B checks/check_grids.py | diff -u checks/check-results.json -
python3 -B checks/independent-checks.py | diff -u checks/independent-results.json -
```

The independent program checks 3,217 first-grid counts and 1,440 grouped finite corrections, including 427 that require cancellation. The general bounds are proved in the manuscript. [LaTeX source](paper/growing-period-dirichlet-values.tex) · [Audit scope](review/final-audit-summary.txt) · [Build instructions](README.txt) · [Source inventory](sources/README.md)

The manuscript and explanatory text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The programs are licensed under [Apache-2.0](LICENSE).
