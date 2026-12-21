# An asymptotic lower bound for the number of irrational even beta values

twinheterodox, 17 November 2026

Read [`output/pdf/asymptotic-even-beta-counts.pdf`](output/pdf/asymptotic-even-beta-counts.pdf). The complete LaTeX source
is [`paper/asymptotic-even-beta-counts.tex`](paper/asymptotic-even-beta-counts.tex).

For even s, let I(s) count the irrational values among beta(2), beta(4),
..., beta(s). The paper proves

```text
liminf I(s)/sqrt(s log log s/log s) >= 2 sqrt(kappa/3),
kappa = zeta(2) zeta(3)/zeta(6).
```

The constant rounds to 1.6098018250. The bound also holds after omitting any
fixed finite prefix. The proof gives an asymptotic result. For a bound with
an explicit starting index, see the companion project [`../even-beta-counts/`](../even-beta-counts).

The determinant construction adapts the odd-zeta method of Fischler, Lai,
Sprang and Zudilin to the character modulo four. Only fractions with reduced
denominator divisible by four contribute. Restricting the numerator to
those fractions preserves the zeros used for cancellation and divides the
leading arithmetic cost by three.

## Lean formalization

The [pinned Lean 4 proof](https://github.com/twinheterodox/dirichlet-series/blob/2a84c56b9c6b0da6f658e14889297a9e3c887a8d/asymptotic-even-beta-counts/lean/README.md) establishes Theorem 1.1 with the stated
constant for all sufficiently large even cutoffs, even after deleting any fixed finite set of indices. It uses periodic finite
grids and a real recurrence. The [independent statement](lean/AsymptoticBetaChallenge.lean)
and [reproduction instructions](lean/README.md) accompany the proof.

## Reproduction

Run these commands from the asymptotic-even-beta-counts directory.

```sh
python3 -B checks/verify_count_examples.py
python3 -B tools/build_paper.py
```

The finite checks use Python 3 and SymPy. Building the PDF uses pdfLaTeX and
Poppler's pdfinfo. See [`checks/README.md`](checks/README.md) for the calculation and its scope.

## Supporting records

- [`checks/count-examples.json`](checks/count-examples.json) Exact outputs and tail witnesses
- [`sources/reading-record.json`](sources/reading-record.json) Editions, digests and reading scope
- [`review/independent-audit-2026-11-17.txt`](review/independent-audit-2026-11-17.txt) Original proof and proposed improvement
- [`review/restricted-grid-correctness.txt`](review/restricted-grid-correctness.txt) Review of the strengthened proof
- [`review/restricted-grid-exposition.txt`](review/restricted-grid-exposition.txt) Review of its exposition
- [`review/publication-record.json`](review/publication-record.json) Audit versions and publication checks
- [`paper/build-record.json`](paper/build-record.json) Source, PDF and build information
- [`SHA256SUMS.json`](SHA256SUMS.json) Checksums of the publication files
