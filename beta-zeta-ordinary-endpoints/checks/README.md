# Checks for paths from −1 to i

From the paper directory run `python3 -B checks/verify.py` with Python 3 and mpmath (tested with 1.3.0). Compare with [the expected output](expected.txt).

* **Interpolation.** For each length $k$ from 1 to 40, use the $k$ windings from 0 to $k-1$ in Lemma 2. Repeat with windings from 1 to $k$. Check evaluation at $1/4$ through degree $k-1$ and compute the nonzero error at degree $k$ from the polynomial with those windings as roots. At length two the integral of $aa$ must be $3T^2/32$ for the original two paths.
* **Word products.** Through length nine, test which words can contribute to $a^{k-1}b$ after multiplication on either side by a word containing $b$. Check separately that multiplying $a^k$ on either side by any such word gives zero in the truncated algebra of Section 4.
* **Integration.** For lengths 1 through 7, integrate directly using the logarithmic coordinate $z=-\exp(s)$ along each of the three path segments. The outer integrations give the kernel $(\Delta_m-s)^{k-1}/(k-1)!$. The two sets of $k$ paths overlap, so $k+1$ individual integrals test both formulas. Compare with equation (1), the residue classes modulo four and the two examples on page one. Recover $G/\zeta(3)$ from each set of paths.

The first two checks are exact. The last uses 55 decimal digits and an absolute tolerance of $10^{-38}$ without certified rounding bounds. These tests do not establish the external period, comparison or arithmetic theorems.
