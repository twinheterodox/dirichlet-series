# Review guide

[Manuscript](../output/pdf/local-divisor-sums.pdf) · [Source](../paper/local-divisor-sums.tex) · [Verification](../checks/README.md) · [Build record](../paper/build-record.json)

Independent AI audits reviewed the mathematics and exposition of the eight-page draft on 27 December 2026 and the fifteen-page draft on 28 December. Both found no substantive proof gap. The second audit covered the placement of the runs, the probability table, the direct interval result and the original Poisson limit for the total over a fixed window. Both audits reproduced the corresponding artifacts and ran independent finite checks.

The current revision adopts the title *Matching divisor counts before and after sampling*. It puts the explanation of $1/e$ immediately after the opening table, states a concrete list size and interval length there, and moves the binary-place estimates to Appendix A. The further results below develop arguments supplied in the second audit. This revision has received local mathematical and computational checks. No independent review of the final wording is claimed. The [Lean proof guide](https://github.com/twinheterodox/dirichlet-series/blob/d2ccbb9fe73c71ff93bb0729afdcabf759f6db65/local-divisor-sums/lean/README.md) explains how a different construction establishes the claims in the abstract without extra mathematical assumptions. The points below concern the arguments in the manuscript and remain separate from that proof.

## New arguments to check

1. **Theorem 1 and §4.2.** The list size and error bound $B(X)$ may be any prescribed function with $B(X)\ge1$ and $\log B=o(T)$, where $T=\log\log X$. The table can depend on the function. One table then works at all sampling scales. The supremum over neighbouring scales handles irregular growth. Verify $\log U=o(t)$, the shortening of the runs by $\log_2 U$ and the remaining room for the correction. The bound $B(X)/H\ll T^{-2}$ is needed only on dyads with $t=T+O(1)$.
2. **Sections 4.3 and 5.** The placement comes first, then a dyadic target in the resulting interval, then the residues of the counts. The large modulus still leaves the target feasible. At every principal end there are eventually at least two multiplicity-one primes. This makes the original count even and the prescribed count odd. Check the list bound over all truncated strings and the uniform window estimates after clipping and digit transfers.
3. **Proposition 6 and §§6.1–6.2.** For a single start, the restricted prime quotients at all positions together consult distinct blocks. Before fixing the placement their counts are independent. Include all joint point events in the variance and summability argument, for every fixed $J$. Convergence of the total alone would not imply joint independence.
4. **Sections 6.3–6.4.** For one prime the expected number of discrepant questions across the entire fixed window is $O_J(1/T)$. Hence the vector of counts is unaffected with probability tending to one. The estimates are uniform in the list, though the exceptional starts can depend on it. For lists without the set $A_0$, one extra member is allowed in the upper-bound argument, retaining the same tolerance. The success probabilities are uniform in the interval length. The joint limit is for fixed length.
5. **Section 6.5.** In this comparison the common bound on list size and error is larger. One colouring controls every divisor of each good parent simultaneously. The list is chosen before sampling, but the successful member can vary between rows. The comparison leaves a gap between the two ranges of list sizes.

## Other points to check

- **Proposition 3.** Sharpness applies to the full class of tables reporting between half and all of the divisors, with no claim of sharpness for the constructed example.
- **Theorem 2 and Corollary 4.** Check the range of Goudout’s theorem, conversion of real starts to integer ones, the endpoint of the length comparison and the subsequence argument.
- **Lemma 5.** Check parity with reserved primes, the inverse on each prefix and the cost of avoiding previously used corners when prime powers grow.
- **Lemma 7 and §8.** Check the weak-pair reciprocal bound and the two multiplier ranges. Each changed divisor exceeds the interval length.
- **Appendix A.** The number of principal ends is still asymptotic to $X/T$ on $(X,2X]$. Their odd counts and the multiplicity-one primes give the main terms of both estimates.

See the [reading guide](../sources/README.md) for the external inputs.
