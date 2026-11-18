Irrational values of Dirichlet series with growing period
twinheterodox, 18 November 2026

For every fixed 0<η<1 the lower count holds simultaneously for all periods
D≤s^(1−η), either parity and all nonzero rational periodic coefficients.
Theorem 1.1 gives the constants for general and unit-supported profiles.
Corollary 6.1 improves the fixed-period leading coefficient at even
exponents by a factor of 2/√3 for each of the two rational components
of the quartic character modulo five. At every odd exponent j≥3 both values are
transcendental. The count is by exponent.

Reading and reproduction

  paper/growing-period-dirichlet-values.tex
  output/pdf/growing-period-dirichlet-values.pdf

From this project directory run

  python3 tools/build_paper.py

The script runs pdfLaTeX three times and verifies the final log before
copying the reader PDF to output/pdf. It uses TeX Live with Latin
Modern, AMS-LaTeX, mathtools, geometry, microtype, xcolor and hyperref.
Build details are in paper/build-record.json.

To reproduce the two sets of finite checks from this directory, run

  python3 checks/check_grids.py
  python3 checks/independent-checks.py

The expected outputs are checks/check-results.json and
checks/independent-results.json, respectively. Both programs use only
the Python standard library (Python 3.9 or later). The first reconstructs
the physical fractions. The independent program checks first-grid counts,
sparse fraction sets, local Taylor coefficients and the sums in the
finite correction. The paper proves the asymptotic estimates and the
nonvanishing criterion.

The underlying 18 November research proof received an independent
cooperating-agent review. The project review directory contains the
author's separate checks of the mathematical transfer and the exposition.
A separate agent reviewed the first typeset draft for mathematics and
exposition, checked the ensuing revision and reproduced its PDF. The
manuscript report, the author's response and the reviewer’s follow-up
are in the same directory. The subsequent exposition pass is recorded
in review/reader-exposition-review.txt. A final independent audit of
that revision verified both theorem statements. The current reader
copy includes its page-two footnote on Kumar and Tosi’s Lemma 18 and
its direct proof of the grid count in (2.7).

The manuscript and explanatory text are licensed under CC BY 4.0.
The programs are licensed under Apache-2.0. See LICENSE for the
software terms.
