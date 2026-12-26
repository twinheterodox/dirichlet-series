# A sharp uncertainty principle for Möbius inversion

[Read the paper](output/pdf/mobius-uncertainty.pdf) · [LaTeX source](paper/mobius-uncertainty.tex) · [Verification archive](output/pdf/mobius-uncertainty-checks.zip)

Suppose $f(n)=\sum_{d\mid n}g(d)$, with $g$ a nonzero complex arithmetic function. When $g(1)=1$, at least one of $f$ and $g$ is nonzero at each prime. At a product of two primes, both functions can vanish. How sparse can the two supports be at the same time?

[Pollack and Sanna, §6](https://doi.org/10.1017/S0004972712001128) gave examples where both functions have $O(x/\sqrt{\log x})$ nonzero values through $x$. They asked whether one could replace the exponent $1/2$ by a larger number.

**The exponent $1/2$ is best possible.** Even a factor tending arbitrarily slowly to infinity cannot be saved on one side while keeping the same bound on the other.

## Unequal bounds

Write $A_u(x)$ for the number of indices $n\le x$ at which $u(n)\ne0$. For $\alpha,\beta>0$, Theorem 1 shows that a nonzero pair can satisfy

$$
A_f(x)\ll\frac{x}{(\log x)^\alpha},\qquad A_g(x)\ll\frac{x}{(\log x)^\beta}
$$

exactly when $\alpha+\beta\le1$. For example, a saving of $(\log x)^{3/4}$ for one function allows a saving of $(\log x)^{1/4}$ for the other, and this is sharp.

## Sharp leading constants

The two functions have the same first nonzero index $a$. At $\alpha+\beta=1$, Theorem 2 determines exactly which positive constants $U,V$ can hold in the two bounds for all sufficiently large $x$.

$$
A_f(x)\le U\frac{x}{(\log x)^\alpha},\qquad A_g(x)\le V\frac{x}{(\log x)^\beta}
\quad\Longleftrightarrow\quad
UV>\frac{6\sin(\pi\alpha)}{\pi^3 a^2}
$$

Here the left side means that **some pair** starting at $a$ satisfies both eventual bounds. For $a=1$ and $\alpha=\beta=1/2$, the infimum of the common constant is $\sqrt{6/\pi^3}=0.43989681358\ldots$. It is never attained. Section 4 explains why a single nonsquarefree index forces a strict inequality and how moving finitely many primes produces examples arbitrarily close to equality.

## The finite inequality

Put $H_u(x)=\sum_{n\le x,\,u(n)\ne0}1/n$. Theorem 3 gives, for every real $X\ge1$,

$$
a^2 H_f(aX)H_g(aX)\ \ge\ \sum_{n\le X}\frac{\mu^2(n)}{n}.
$$

Equality holds for every $X$ exactly when $f$ is supported on the singleton $\{a\}$. The key step is a weighted inequality for subset sums on any finite family closed under taking subsets. Section 2 gives a five-element example showing why one cannot simply split each set between the two supports.

## Dirichlet convolution

Section 5 extends the finite support inequality to convolution by a multiplicative function. For a kernel of positive support density, the same tradeoff between the exponents holds. The input can be arbitrary.

Section 6 answers [Sanna’s question on the best density constant](https://arxiv.org/pdf/1303.5617v1#page=7) for **multiplicative** inputs. It gives an approximation by finite systems of linear equations with a relative error bound after normalization. Inverting the kernel preserves the infimum but can change whether it is attained.

| Kernel | Infimum | Minimizing input |
| --- | --- | --- |
| $k$-fold divisor function $d_k$ | $1/\zeta(k+1)$ | None |
| Dirichlet inverse of $d_k$ | $1/\zeta(k+1)$ | Only the point mass at $1$ |

If both the kernel and its inverse are nowhere zero, the sharp uniform lower bound is $1/\zeta(4)$.

## Lean

The [Lean formalization](https://github.com/twinheterodox/dirichlet-series/blob/7b7e2f5c4c3fbf66630509c85df83a3d00a31231/mobius-uncertainty/lean/README.md) proves the endpoint obstruction in Theorem 1 and the strict product inequality in Theorem 2 as stated. For the existence criteria it assumes the mean value formula for multiplicative sets with bounded discrepancy in the count of primes. Lean constructs the two supports and adjusts both constants.

For Theorem 7 the proof assumes Sanna’s support density formula. It establishes the finite minima, both bounds with error factor $e^{4/T}$, convergence to the normalized infimum and invariance under Dirichlet inversion. The guide lists all ten results and states the two external inputs. Separate statements of the finite and general convolution bounds, their equality and density consequences, the special kernels and the numerical examples are outside this selection.

## Reproduction

- [Sources and scope](sources/README.md)
- [Exact finite checks](checks/README.md) · [Recorded results](checks/expected-output.txt)
- [Build script](tools/build_paper.py) · [Build record](paper/build-record.json)

Run from this directory with Python 3.10 or newer, pdfLaTeX and Poppler’s `pdfinfo` installed. The LaTeX source uses the AMS packages, `newtx`, `geometry`, `microtype`, `xcolor` and `hyperref`.

```sh
python3 tools/build_paper.py
```

The script compiles the paper in two clean directories, compares the PDFs and verification archives byte for byte, and checks the output of the extracted program against the transcript.

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
