# Krisman’s kernel and its square recover every even Dirichlet beta value

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/recovering-even-beta-values.pdf) · [LaTeX source](paper/recovering-even-beta-values.tex) · [Verification code](checks/verify.py)

We originally wanted to prove that $\beta(4)$ is irrational. Krisman located an irrational number among $\beta(4),\beta(6),\ldots,\beta(36)$, and we used the square of his kernel to do the same for a list starting at $\beta(6)$. Goel has since proved that **every positive even beta value is transcendental**. [Krisman’s theorem](https://hexagonmath.org/2610.00285v2) · [Our powered-kernel paper](https://hexagonmath.org/2611.00336v1) · [Goel’s Theorem 1.1](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/blob/main/paper/Goel_catalans_constant_and_its_cousins_are_transcendental.tex)

What did the two irrationality proofs discard? Krisman used the second derivative of his kernel $R_n$, and we used the fourth derivative of its square. Keep those starting orders and allow every higher even derivative. **The resulting alternating sums recover every positive even beta value from $\beta(4)$ onward.** By Goel’s theorem, Catalan’s constant $G=\beta(2)$ remains transcendental over their field. Adding the undifferentiated sum of either function recovers $G$ by rational arithmetic.

Theorem 1 and Corollary 4 give the explicit inverses for $n=480$ and $n=480p$ for every sufficiently large prime $p$. When both lists start at derivative order zero, the first 34 sums of the kernel and the first 16 of its square recover $\beta(2),\beta(4),\ldots,\beta(100)$. At the original orders of two and four, 35 kernel sums and 16 square sums recover $\beta(4),\beta(6),\ldots,\beta(104)$. Raising both starting orders by two shifts each block by one beta value. These recovery formulas require only rational arithmetic.

Using Goel’s joint algebraic-independence theorem, Corollary 5 shows exactly what is lost if only $R_n$ is retained. Even after taking every even derivative, the first sixteen even beta values, from Catalan’s constant through $\beta(32)$, remain algebraically independent over the field of the sums and the constants specified in §4. Adjoining those sixteen values generates the full field, as does adjoining the first sixteen even derivative sums of the square.

## Lean

[Verified targets and proof sources](https://github.com/twinheterodox/dirichlet-series/blob/2c8eaf610dbd8dc09e98c67fe001af07543f088e/recovering-even-beta-values/lean/README.md) · [Current project](lean/README.md)

**Historical scope.** The first six results cover convergence and affine inversion for general kernels. The earlier exclusion of the fixed kernels, field equality for those kernels and transcendence applies to that initial selection.

**Current scope.** Four further results treat the kernel at 480 and its square. They assume the local polynomial congruences, coefficient identities and reflection relations documented in the guide. Inversion also uses the five modular checks. Lean derives the partial fractions and coprimality. The two lists of sums starting at orders two and four and the beta values from β(4) onward generate equal rational spans after adjoining 1, and equal fields. Either order-zero sum restores Catalan’s constant. Its transcendence over the field of the two lists additionally assumes Goel’s joint algebraic independence of the positive even beta values. Prime dilation remains outside this selection.

## Reproduce the certificate

From this directory, with Python 3.8 or newer, run

```sh
python3 -B checks/verify.py
```

The [verifier](checks/verify.py) computes all coefficients from the linear factors. It expands each function at every pole, checks the partial fractions at an ordinary point, and evaluates the Sylvester determinants. The two functions in the table are the original kernel and the rational function obtained by removing its two outermost triple zeros. At each of two primes, the program checks the two constant terms and the three pairwise resultants printed in §3.1. It also computes the determinant for the 51 sums starting at the original derivative orders.

A [second calculation](checks/check_by_products.py) constructs the full polynomials, translates them to each pole, and checks a Bézout identity for each of the four systems, of sizes 50, 67, 85 and 51. With python-flint 0.9.0 installed, run

```sh
python3 -B checks/check_by_products.py
```

The programs print the same four rows. The proof in §3.2 explains why the finite certificate implies the assertion for all sufficiently large primes.

## Build the paper

With pdfLaTeX and Poppler’s `pdfinfo` on the executable path, run

```sh
python3 -B tools/build_paper.py
```

The [build record](paper/build-record.json) identifies the source, compiled PDF and TeX engine. Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
