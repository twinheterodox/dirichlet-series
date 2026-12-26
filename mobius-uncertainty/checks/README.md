# Finite checks for the Möbius support inequalities

Run these commands from the paper directory or the root of the extracted verification archive. The program needs Python 3.10 or later and uses only the standard library.

```sh
python3 checks/check.py
python3 checks/check.py | diff -u checks/expected-output.txt -
```

The second command compares the output with the recorded transcript. All tests use integers or exact rational arithmetic. The paper proves the results without relying on the computations.

## Subset sums and equality

The program enumerates every nonempty family closed under taking subsets of a fixed ground set. It includes families omitting some of the ground elements. On each family it tests all arrays with a nonzero value at the empty set. The coefficients belong to the additive group of integers modulo the indicated modulus.

| Ground elements | Modulus | Families | Arrays | Equalities |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 2 | 167 | 159,553 | 489 |
| 3 | 3 | 19 | 8,066 | 110 |
| 3 | 4 | 19 | 73,911 | 165 |

The weights are the first three or four terms of $2/3,5/2,1/5,3/7$. A common denominator clears all face weights. The code evaluates every subset sum directly. It separately constructs all predicted equality cases by partitioning the elements that actually occur and checking whether all unions across the partition are allowed.

The five-element example in §2.1 is evaluated over the integers. All seven supported subsets have complementary sum zero.

## First nonzero index and convolution

- For $1\le a,n\le100$, the program compares all divisors of $an$ with the grouped description in §3.1. It also inverts the point mass at $a$ by recursion and compares the product in Theorem 3 with a direct squarefree count weighted by reciprocals.
- For $1\le a\le72$ the program works on all eligible squarefree $n\le72$ in Theorem 5. It inverts the coefficient vectors of $f(an)/\nu(n)$ by subtracting the rows of earlier divisors. It checks the restrictions on the possible indices and the mass bound $a/v$ for each contributing column, including the two coefficients $1$ and $-1/4$ at $a=2$, $v=3$ for the divisor function. The three multiplicative kernels have prime-power values $j+1$, $(-1)^j(j+p)$ with the value at $j=1$ set to zero for $p\equiv2\bmod 3$, and $p-j$ with all values at $p=3$ and $j\ge2$ set to zero.

## The strict bound in Theorem 2

For every nonsquarefree $m\le100$ and every squarefree $r\le100$ coprime to $m$, the checker verifies both identities in §4.2 as equalities of coefficient vectors. For each fixed $m$ it checks that all the indices $dr$ with $d\mid m$ are distinct as $(d,r)$ varies.

At $s=2$, two integer inputs per $m$ test the extra contribution to the product. One has $F(m)=0$ and the other has $c(m)=0$. The left side uses the union of the squarefree indices through 100 and all the indices $dr$ above. The first sum on the right uses the squarefree indices through 100, and the second uses the subset coprime to $m$, multiplied by $m^{-4}$.

Machin’s formula for $\pi$ and alternating-series bounds for the two arctangents certify the first eleven decimal places of $\sqrt{6/\pi^3}$.

## Prime-power minima

For every pair of proposed supports the program imposes the zeros outside the supports and fixes the input constant at one. Integer elimination tests consistency over the rationals. Since the systems have rational coefficients, this also tests consistency over the complex numbers. The cost uses the allowed supports. Minimizing over all choices gives the exact minimum because a solution with extra zeros is also tested with its actual supports.

The tests use primes $2,3,5,11$ and compare the **unnormalized** product of the two support sums with the formula in the proof.

- For each $1\le k\le7$, both the $k$-fold divisor function and its inverse are tested at truncation orders $1\le h\le6$. The predicted product is $\sum_{i=0}^{\min(h,k)}p^{-i}$.
- For $h>k$ the program records every pair of supports giving the minimum. For $d_k$ it checks that the unique pair consists of the indices $0,\ldots,k$ on the input side and only $0$ on the output side. For the inverse it checks the reverse. The restriction $h>k$ matters. At $h=k$, a constant input and a constant output tie because the truncation drops every term beyond degree $k$.
- For the example in Corollary 9 and its inverse, the orders are $3\le h\le6$. The predicted product is $(1+1/p)(1+1/p^2)$. The two local series identities are checked through each truncation.

These finite tests do not verify the limiting estimates, the external density theorems or the universal statements.

Project-owned code, documentation and data are distributed under the Apache License, Version 2.0. The full text is in `LICENSE` at the root of the repository and at the root of the verification archive.
