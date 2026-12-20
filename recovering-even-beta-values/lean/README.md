# Krisman's kernel and its square recover every even Dirichlet beta value

[Hexagon 2612.01853v1](https://hexagonmath.org/2612.01853v1) · [Paper](../output/pdf/recovering-even-beta-values.pdf) · [Statements](BetaRecoveryChallenge.lean) · [Solution](BetaRecoverySolution.lean) · [Metadata](formalization.yaml)

At $n=480$, take the even derivative sums starting at order two for Krisman’s kernel and four for its square. The first 35 and 16 sums respectively give a rational affine system for $\beta(4),\beta(6),\ldots,\beta(104)$. Either undifferentiated sum then recovers Catalan’s constant. The two infinite lists generate the same field as the even beta values from 4 onward.

**Conditional reduction for the fixed functions.** The four new statements in [Fixed.lean](BetaRecovery/Fixed.lean) take finite arithmetic facts as explicit hypotheses. A [separate checker](fixed_check.py) reproduces them outside Lean. The conclusion that Catalan’s constant is transcendental over this field also assumes the joint independence of positive even beta values. The six general results below require neither external calculation nor independence.

## From the coefficients to the functions

[Definitions](BetaRecovery/Definitions.lean) spells out equation (1) at 480. The numerator has the factor $2t+481$ and the 1,602 triple zeros from $-1041$ through $560$. At address $a$ the pole is $-a-1/2$, with denominator exponent $B_a=8+\#\{\kappa:3\kappa\le\min(a,480-a)\}$ for the 27 listed indices. [FixedData](BetaRecovery/FixedData.lean) defines the local checks.

For power $q$, let $w=t+a+1/2$, $r=qB_a$, $N$ be the numerator and $D_a$ the denominator of that power with the factor $w^r$ removed. For each address the computation checks

$$
  D_a \sum_{i=1}^r c_{a,i} w^{r-i} \equiv N^q \pmod{w^r}.
$$

Here $N$ is the numerator of the original kernel before taking powers. The program also checks reflection $c_{480-a,i}=(-1)^i c_{a,i}$ and uses zero coefficients above order $r$. These are the premises of `localData`. In [Patch](BetaRecovery/Patch.lean), Lean proves that the difference after clearing denominators is divisible by every pole power, hence by their product. The difference has smaller degree, so it vanishes. [Identify](BetaRecovery/Identify.lean) proves equality of the functions on $t>-1/2$ and transfers all derivatives at nonnegative integers. [Reflection](BetaRecovery/Reflection.lean) proves the signed odd orders vanish, including at the central pole.

## What the four statements check

- `fixed_evaluation` proves convergence and the affine formula for each even derivative of a power with the given finite data. This uses only `localData` and `rowData`. The latter records the signed even coefficients in the normalization below and an upper bound on the degree.
- `fixed_window` proves invertibility of the shifted system and the assertion about either zeroth sum. Its further hypothesis `residues` supplies five modular checks. [Residues](BetaRecovery/Residues.lean) proves the exact degrees, nonzero constant terms and coprimality over the rationals.
- `fixed_orders` uses the same inputs to prove the two lists and the beta values generate identical rational subspaces after adjoining 1, and identical fields. Quantifying over all rational subspaces expresses both directions of recovery.
- `catalan_transcendental` uses [Goel, v1.03, Theorem 1.1](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/73dd4b5b8b8bcb23f376cc7734620edf36652f63) for the primitive character modulo four at the positive even integers. The hypothesis is algebraic independence over $\mathbb Q$ of the family $i\mapsto\beta(2i+2)$ for $i\ge 0$. [Fields](BetaRecovery/Fields.lean) separates its first member from the tail and extends scalars to the field of fractions. Field equality then gives the conclusion about the sums.

## Reproducing the external calculation

Run `python3 fixed_check.py` with Python 3 and `python-flint` 0.9.0. It uses four worker processes. It computes the principal parts in $2w$, verifies the congruences in $w$ by exact multiplication and checks both members of each reflected pair. It clears the common denominator of each rational polynomial, then reduces the two integer polynomials modulo 10007.

| Power | Degree | Denominator mod 10007 | Constant mod 10007 | Leading coefficient mod 10007 |
| --- | ---: | ---: | ---: | ---: |
| 1 | 16 | 1177 | 4659 | 7959 |
| 2 | 34 | 8195 | 6079 | 8855 |

The resultant is 8627 modulo 10007. The paper’s first row gives 4016 in the $x$ coordinate. If $a=1177\cdot 2^{8621}/4$ and $b=8195\cdot 2^{17242}/4$, the conversion multiplies 4016 by $a^{34}b^{16}4^{-16\cdot34}$ modulo 10007. The checker compares both constants and this resultant with the paper. The [original programs](../README.md#reproduce-the-certificate) independently reproduce the manuscript table.

## How the data specify a function

A [table](BetaRecovery/Definitions.lean) records rational coefficients $c_{a,k}$ for $0\le a<w$ and $1\le k\le 2b$, where $w$ is its width and $b$ its depth. Use zeros to pad a table. The function is

$$
F(x)=\sum_{a=0}^{w-1}\sum_{k=1}^{2b}\frac{c_{a,k}}{(x+a+1/2)^k}.
$$

The implementation pairs orders $2j+1$ and $2j+2$. At order $i+1$ it puts $i!$ in the numerator of the pole and divides its coefficient by $i!$. The hypothesis `presents t P` requires zero signed coefficients at all odd orders and

$$
[X^j]P=\frac{\sum_{a=0}^{w-1}(-1)^a c_{a,2j+2}}{(2j+1)!}\quad(0\le j<b),\qquad \deg P<b.
$$

Write $J_h$ in the code for the paper’s $J_{2h}(F)$. The limit uses the first $M$ terms in order as $M$ tends to infinity. The value $V_j$ is $2^{2j+2}(2j+1)!\,\beta(2j+2)$.

## Six general statements proved as stated

| Declaration | What the proof establishes |
| --- | --- |
| [evaluation](BetaRecovery/Evaluation.lean) | The row calculation of Lemma 2. For every $h$, the partial sums converge to $r+\sum_j [X^j]P\,V_{h+j}$ for a rational $r$. |
| [recovery](BetaRecovery/Windows.lean) | Lemma 3. Given two tables with coprime polynomials of degrees $d,e$, take $e$ consecutive sums from the first and $d$ from the second, both starting at order $2h$. Lean proves both affine identities and invertibility, with the diagonal factors included. |
| [fifty_values](BetaRecovery/Windows.lean) | At degrees 16 and 34 the 34 plus 16 sums give every window from $\beta(2h+2)$ through $\beta(2h+100)$. The first inverse row at $h=0$ recovers Catalan’s constant. |
| [original_orders](BetaRecovery/Windows.lean) | If also $P(0)\ne0$, the 35 plus 16 sums starting at derivative orders two and four recover $\beta(4),\ldots,\beta(104)$. The coefficient polynomials for this system are $P$ and $XQ$. |
| [all_orders](BetaRecovery/Orders.lean) | With the same assumptions, a rational subspace of the reals containing 1 contains both infinite lists starting at those orders exactly when it contains every even beta value from $\beta(4)$ onward. This implies equality of the generated fields. |
| [restore](BetaRecovery/Restore.lean) | From the 51 observations and 1, either order-zero sum restores $\beta(2)$ by rational linear combinations. Using the second sum also requires $Q(0)\ne0$. |

The [even derivative formula](BetaRecovery/Atoms.lean) shifts the normalized pole order by twice the derivative index. The [shift calculation](BetaRecovery/Shifts.lean) treats the endpoint contribution directly. The last term tends to zero. In the [sum over each pole order](BetaRecovery/Layers.lean) the signed odd coefficients cancel before taking limits, including for simple poles. The surviving even orders give beta values. The proof identifies the [shifted rows](BetaRecovery/Columns.lean) of the scaled [Sylvester matrix](BetaRecovery/Recovery.lean) and uses its nonzero resultant. It takes no affine evaluation as an assumption.

## Outside this selection

The prime-dilated family, the cube, the single-kernel and odd-derivative results and the telescoping criterion remain outside this selection. Lean does not verify the external calculation or prove Goel’s theorem.

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build BetaRecoverySolution
lake build BetaRecoveryChallenge
sh compare.sh
```

The [Solution](BetaRecoverySolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof library contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
