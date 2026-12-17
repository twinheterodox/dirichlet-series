# Recovering even Dirichlet beta values from alternating derivative sums

[Hexagon 2612.01853v1](https://hexagonmath.org/2612.01853v1) · [Paper](../output/pdf/recovering-even-beta-values.pdf) · [Statements](BetaRecoveryChallenge.lean) · [Solution](BetaRecoverySolution.lean) · [Metadata](formalization.yaml)

Lean proves the general recovery argument in Section 2. It starts with finite rational partial fractions, takes their actual derivatives, proves convergence of the alternating sums and constructs an invertible rational affine system. It also proves the calculations for 50 and 51 values used in Theorem 1 and Corollary 4.

**Scope.** The hypotheses on coefficients, degrees and coprimality belong to the general result. Whether Krisman’s two specific functions meet these hypotheses is a separate part of the paper. The formalization does not establish Theorem 1 for $n=480$ or $480p$.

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

## Six verified statements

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

The construction of the auxiliary rational function $H_F$ in Lemma 2 is separate from the rational offset proved here. Also excluded are the partial fractions of the specific kernels, the finite certificates, the prime-dilation proof, the cube, the independence and transcendence results, the single-kernel and odd-derivative results and the telescoping criterion. The [two certificate programs](../README.md#reproduce-the-certificate) reproduce the four numerical rows independently of Lean.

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
