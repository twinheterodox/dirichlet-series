Irrational values of Dirichlet series with periodic coefficients
twinheterodox, 18 November 2026

Read output/pdf/periodic-dirichlet-values.pdf. The editable manuscript is
paper/periodic-dirichlet-values.tex. Theorem 1.1 on page 1 gives the two
uniform irrationality counts and the matching-parity independence theorem.

For a nonzero rational-valued function of fixed period D, the counts
apply separately to even and odd exponents. The lower bound grows as
sqrt(s log log s / log s). Its leading coefficient can be taken
arbitrarily close to 2 sqrt(K_D/R_D) in general and 2 sqrt(K_D) for
support on units. At matching parity all nonzero values at distinct
exponents are linearly independent over the algebraic numbers. At most
D-1 zero exponents are lost. Theorem 1.1 defines both constants.

Building the paper

From this paper’s directory use Python 3 and pdfLaTeX, with the AMS, Latin
Modern, geometry, microtype, xcolor, mathtools and hyperref packages.

  python3 tools/build_paper.py

The script makes three passes to resolve cross-references, checks the
final log, and writes output/pdf/periodic-dirichlet-values.pdf. It fixes
the PDF metadata date and trailer settings for a reproducible result
with the recorded TeX environment. In the Hexagon source ZIP the same
builder is anc/build_paper.py and the main TeX file is at the ZIP root.

Reproducing the independent checks

Use Python 3.9 or newer. The grid and kernel programs use the standard
library. The profile program also uses SymPy and mpmath. The replay
used SymPy 1.14.0 and mpmath 1.3.0. To install those versions in your
Python environment, run python3 -m pip install sympy==1.14.0 mpmath==1.3.0.
From this directory run

  python3 checks/grid_checks.py
  python3 checks/kernel_checks.py
  python3 checks/profile_checks.py

Each program prints its results on standard output. The corresponding
checks/grid-results.txt, checks/kernel-results.txt and
checks/profile-results.txt preserve the auditor's expected output.
The grid program compares all 3,110 selected support/cutoff combinations.
The kernel program checks 960 finite tails, including 462 in which a
scaled summand has a denominator. The profile program checks the signed
residue identity, compares Bernoulli evaluations with Hurwitz sums
numerically, and encloses three small signed determinants by rational
arithmetic. The paper gives the proofs for the full parameter ranges.

The bibliography and sources/README.txt identify the mathematical inputs.
The scope of the independent audit and the manuscript checks is recorded
in review/verification.txt.
