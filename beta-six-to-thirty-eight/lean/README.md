# One of β(6), β(8), …, β(38) is irrational

[Paper on Hexagon](https://hexagonmath.org/2612.01145v1) · [Manuscript](../paper/beta-six-to-thirty-eight.tex) · [Lean statements](Beta38Solution.lean) · [Provenance](formalization.yaml)

For at least one integer $j$ with $3 \le j \le 19$, the alternating series

$$
\sum_{m=0}^{\infty} \frac{(-1)^m}{(2m+1)^{2j}}
$$

has irrational sum. The proof does not specify which of the seventeen sums is irrational.

| Result | Lean theorem | Argument |
| --- | --- | --- |
| Theorem 1, exponents 6 through 38 | `Beta38.interval38` | Fourth derivatives and a determinant |
| Proposition 11, exponents 6 through 54 | `Beta38.interval54` | The same witness belongs to the larger interval |

Both statements give the series explicitly. The appendix's independent construction of a single linear form and the cited result on Catalan's constant are outside the formalization.

[Goel's later preprint, Theorem 1.1](https://hexagonmath.org/2612.01631v1) concerns primitive characters with $\chi(-1)=(-1)^{k-1}$ for $k\ge 2$. The primitive character modulo four is odd, so every even $k$ qualifies and $L(k,\chi_{-4})=\beta(k)$. The claimed joint algebraic independence would give transcendence of every value in both intervals. Goel uses [period results for mixed Tate motives](https://hexagonmath.org/2612.01575v1). We have not verified those preprints. The determinant proof here uses fourth derivatives and divisibility of minors to remove eight candidates from the single-form interval without a period conjecture.

## Proof

[The final argument](Beta38/Final.lean) combines three estimates. If every value in the interval were rational, the arithmetic lower bound on a nonzero minor would eventually exceed the analytic upper bound.

1. [Rank](Beta38/Rank.lean). The fourth derivatives define a Hankel matrix. The Pearson relations and an [exact calculation with the seed matrix](Beta38/Rank/IndepSeed.lean) give the rank needed to select the minor. For the 18 by 20 seed, Lean checks an integer right inverse up to a nonzero scalar.
2. [Arithmetic](Beta38/Arith/Assembly.lean). The [odd-prime calculation](Beta38/Arith/GlobalMain.lean) gives the constant $-1547/10$. The [2-adic estimate](Beta38/Arith/TwoAdicMain.lean) contributes $-94\log 2$.
3. [Analysis](Beta38/Analytic/Assembly.lean). The [contour argument](Beta38/Analytic/CoreMain.lean) and [checked inequalities](Beta38/Analytic/CertMain.lean) give the constant $-220$. Lean proves $-220 < -1547/10 - 94\log 2$.

The finite subdivisions for the last two steps differ from the paper's. The weaker bounds suffice. The Lean kernel checks the certificates embedded in the proof. Rebuilding does not require the programs used to generate them.

## Checking the proof

Use a checkout of this repository with the sibling [krisman-beta](../../krisman-beta/lean/README.md) library in place. Lean and Mathlib are pinned to 4.36.0. Run the following from this directory.

```sh
lake build Beta38 Beta38Solution
lake env lean --version
```

To inspect the axioms, import `Beta38Solution` and run `#print axioms Beta38.interval38` and `#print axioms Beta38.interval54`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

With LeanExport and Comparator on the executable path, run `./compare.sh`. It exports the independent [Challenge](Beta38Challenge.lean) and the [Solution](Beta38Solution.lean) and checks the two targets in [comparator.json](comparator.json). Only the Challenge uses placeholders. It imports Mathlib alone.

## Sources

This project adapts Shawn Krisman's [determinant proof for β(4) through β(22)](https://github.com/telaviv/beta-4-22-irrationality/tree/1874ccafc11f561d9c10bc7485f58b0a2b97e571) to the fourth derivative and a new 34-block profile. [Beta38/Library](Beta38/Library) adapts parts of his [beta-irrationality library](https://github.com/telaviv/beta-irrationality/tree/e8702ef61211e3441965913768efef7a2c692a56). The shared [Lean 4.36 port](https://github.com/twinheterodox/dirichlet-series/tree/a4c83914d801c6696178809f596d3c3563ab8dd8/krisman-beta/lean) supplies the beta series and prime estimates. See [NOTICE](NOTICE) for attribution, including Morley Davidson's work on the determinant method, and [LICENSE](LICENSE) for licensing.
