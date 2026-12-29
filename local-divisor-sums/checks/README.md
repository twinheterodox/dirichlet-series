# Finite checks for Matching divisor counts before and after sampling

From the directory containing this guide run

```sh
python3 -I check.py | diff -u expected-output.txt -
```

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. A successful comparison prints no differences.

- **The four reports.** Try all 256 possible assignments on the divisors of 30. With one report omitted, in order $30,15,10,6$, there are respectively 2, 1, 1, 1 assignments. None matches all four.
- **Direct counts.** Compare the shared-divisor criterion with the attainable vectors on 75 small intervals. For 64 of these, every target in the upper half is attainable. Check 1,000 sharpness examples for the class of tables, then construct and verify 3,000 simultaneous assignments on intervals of length $\lfloor\sqrt{x}\rfloor+1$.
- **Changes on a divisor lattice.** Take eight prime exponents $(2,3,1,2,1,1,1,1)$ and allow at most two coordinates to be lowered. Reserve the first, fourth and fifth primes. For 74 descriptions, compute the effect of flipping every corner using every free vector. There are 326,784 corner and target comparisons.
- **Average and inverse.** For both orientations, compare each of 5,476 matrix entries with the product formula. Check all 5,476 entries of the product with the proposed inverse by exact arithmetic.
- **Interval coverage.** In a finite example with run length 3, modulus 16 and upper digit 256, test 4,208 residue and offset pairs, including all possible forbidden intervals meeting the digit range. Merge the translates of a closed interval of width 32 and check that they cover the required interval.
- **Digit transfers.** Test all 8,192 combinations of six bits and seven weak or strong flags. Each transfer preserves the weighted value, respects the recipient limit and skips the required weak sites.
- **Windows between scheduled ends.** Use spacings $L$ from 2 through 16 and window lengths $J$ from 1 through $2L$. For every starting offset count directly which windows miss all multiples of $L$. Verify the exact count $\max(L-J,0)$ in 2,990 complete periods. Check the error bound for 73,980 stretches of lengths from 0 through $2L-1$.
- **Quotients in different blocks.** Check 62,420 queries on 8,032 windows at $X=2^{32},2^{40},2^{48},2^{56}$. Use lengths $1,2,4,7$ and all divisors between the length (excluded) and $X^{1/8}$ (included).
- **Joint distribution in finite examples.** For three starts, take six prime questions each. Enumerate all 12,000 assignments of block residues across the examples. For each of the 64 possible hit patterns in each example compare its multiplicity with the product of its individual counts.
- **Block edges.** Check 1,365 combinations of length, residue, block size and splitting rule for clipped runs, exceptional sites, transfer recipients and numbers of windows avoiding all scheduled ends.
- **Consecutive prime counts.** At $X=2^{48}$ take windows of length 2, 3 and 4. For each position exactly two prime divisors lie between $J$ (excluded) and 64 (included). Enumerate 9,864 assignments of block residues across the windows and check the multiplicity of every one of the 117 vectors of counts against the product of the individual multiplicities. This checks the finite independence calculation before fixing the block placement.
- **Long lists.** Enumerate all 7,290 colourings of the divisors of 12 and of 30 with three colours. For the 2,190 colourings in which no colour occurs more than three times, construct the three nested sets from §6.5. At every row dividing the parent, test every target from zero to the number of divisors, making 71,040 comparisons.

The small examples use illustrative periods to permit complete enumeration. The asymptotic probabilities rely on the proofs in the paper.

The project-owned code and results are available under the Apache License, Version 2.0. The verification archive includes the license at its root.
