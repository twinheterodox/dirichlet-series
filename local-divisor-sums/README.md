# Matching divisor counts before and after sampling

**twinheterodox**<br>
Prepared with Codex

[Manuscript](output/pdf/local-divisor-sums.pdf) · [LaTeX](paper/local-divisor-sums.tex) · [Verification archive](output/pdf/local-divisor-sums-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

Choose a set $A$ of positive integers. In row $n$, write how many divisors of $n$ belong to $A$. For instance, if $A=\{2,3\}$, row 6 reads 2 because both elements divide 6, and row 10 reads 1 because only one of them divides 10.

We construct a table that no set can match in full. Suppose we know the whole table but need to match only certain rows. How much does it help to know which rows before choosing $A$?

Draw $n$ uniformly among the integers in $(X,2X]$. For example, matching row $n$ and every row $n/p$ for prime divisors $p$ of $n$ means matching rows 6, 3 and 2 together when $n=6$. Here are the best limiting probabilities of matching **all the indicated rows with one set** as $X$ tends to infinity.

| Rows to match | Choose $A$ before the draw | Choose $A$ after the draw |
| --- | ---: | ---: |
| At $n$ alone | $1$ | $1$ |
| Also at $n/p$ for every prime divisor $p$ | $1/e$ | $1$ |
| Also at $n/(pq)$ for every pair of distinct prime divisors | $0$ | $1$ |

**Before the draw.** One fixed set attains all three limits. It consists of the integers with an even number of prime factors counted with multiplicity. Even a list of $\lfloor\log\log X\rfloor$ sets prepared in advance, with a separate choice from the list for each count, has the same limits. For $J$ consecutive starting integers the three probabilities are

$$
(1-J/T)_++o(1), \qquad e^{-J}+o(1), \qquad o(1), \qquad T=\log\log X.
$$

**How large can the list be?** In Theorem 1 we can prescribe any bound $B(X)\ge1$ with $\log B=o(\log\log X)$ for both the list size and the absolute error allowed per count. The table may depend on that function and stays fixed across all sampling scales. For example, the choice $B=2^{T/\log T}$ covers $2^{T^\alpha}$ sets for every fixed $0<\alpha<1$. Section 6.5 shows why some restriction is necessary. A sufficiently large list of nested sets can fit even the counts at all divisors of a sampled integer, with the allowed error, for any table in the natural range.

**Why $1/e$?** The fixed set misses about one count in every $T$ near $X$. A typical integer offers about $T$ prime quotients. Proposition 6 shows that the number of misses at these quotients converges in distribution to a Poisson variable of mean one. Its probability of zero is $1/e$. For any fixed number of consecutive integers, the counts of misses converge jointly to independent Poisson variables of mean one. The same limit holds for lists containing the fixed set, with a miss counted only when every member fails. The results also hold for prime powers.

**After the draw.** We must use a single set for all the counts and match them exactly. Every interval of $\lfloor\sqrt X\rfloor+1$ direct counts starting near $X$ admits such a set. Proposition 3 gives a short proof valid for any table reporting between half and all of the divisors at each row.

The difficult case is matching the quotients as well. Put $s=\lfloor T^{2/3}\rfloor$ and ask for the counts obtained from each integer in the interval by dividing by every factor with at most $s$ distinct prime divisors. At length $\lfloor\exp(T-cs\log T)\rfloor$ our example passes with probability tending to one for each fixed $c>1/3$. Every fixed table with no global explanation fails with probability tending to one for every fixed $c\le 1/3$. The finer transition in the interval length remains open.

Our table has a nonintegral dyadic sum $\sum_{n\ge1}F(n)/2^n$. A single set explaining the whole table would give a counterexample to Erdős Problem 257. Our example admits only local explanations. The problem remains open.

## Lean

The [Lean formalization](https://github.com/twinheterodox/dirichlet-series/blob/d2ccbb9fe73c71ff93bb0729afdcabf759f6db65/local-divisor-sums/lean/README.md) proves all the claims in the abstract for one table. No set matches the whole table. One fixed set attains the limiting success probabilities $1$, $1/e$ and $0$, even when compared with the best choice at each scale. After seeing $n$, one set can meet the third test from $n$ through $n+\lfloor\sqrt{\log X}\rfloor$ with probability tending to one.

The proof constructs a different table and uses no extra mathematical assumptions. The particular construction in Theorem 1, the results on lists, errors, prime powers, longer windows and growing depth, the joint Poisson law and the dyadic sum are outside the formalization.

## Reproduction

From this directory run `python3 tools/build_paper.py` with Python 3.10 or later, pdfLaTeX with New TX fonts and microtype, and Poppler’s `pdfinfo`. The script compares two fresh builds, creates the verification archive twice and replays the packaged checks in isolation. See the [build record](paper/build-record.json).

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). Third-party works retain their own terms.
