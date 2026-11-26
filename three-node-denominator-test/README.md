# A three-node denominator test for approximations to β(4)

[Read the addendum](output/pdf/three-node-denominator-test.pdf) · [LaTeX source](paper/three-node-denominator-test.tex) · [Exact checker](checks/check_approximations.py) · [Recorded results](checks/results.jsonl)

For a signed two-by-two moment determinant, a short sum determines the reduced denominator at a large prime. When the cutoff is $N$ and the prime lies between $N/7$ and $N/5$, only the nodes 1, 3 and 5 enter the test. Proposition 1 gives the congruence modulo the square of the prime. Section 2 shows exactly when adding a node preserves cancellation.

The worked example cancels at least two powers of every sufficiently large prime between $N/5$ and $N$. Each sufficiently large prime in the adjacent interval contributes its full fourth power to the reduced denominator. Theorem 2 proves that these primes alone force the integer linear forms to grow exponentially in absolute value. It also determines the exponential rate of the real error.

This note accompanies [the determinant investigation supplement](../supplement/README.md), especially its section on Euler–Boole truncations. The [source record](sources/reading.json) identifies the editions and passages used.

## Reproduce the calculations

From this directory, use Python 3 with `python-flint` (tested with version 0.9.0). The default run prints one JSON record per cutoff.

```sh
python3 -m pip install python-flint==0.9.0
python3 checks/check_approximations.py
```

The seven cutoffs run from 1,620 to 103,680. Each record gives the reduced denominator’s size and the SHA-256 hash of its decimal expansion, prime counts for the valuation checks, and ball enclosures of the real error and logarithmic rates. At the first two cutoffs the checker also reconstructs the determinant by direct summation and tests the congruence modulo each nonexceptional prime squared. Its independent evaluation of the beta value uses two Hurwitz zeta values. It constructs the approximants entirely by rational arithmetic.

For a short run or the complete exact fraction at the first cutoff, use

```sh
python3 checks/check_approximations.py 1
python3 checks/check_approximations.py --exact 1
```

At the first cutoff the reduced denominator has 3,102 decimal digits and the absolute error is approximately 1.1236885134 × 10⁻¹⁵.

## Build the PDF

Run `make pdf` from this directory with pdfLaTeX and the packages listed in the source. The reader PDF is written to `output/pdf/`.
