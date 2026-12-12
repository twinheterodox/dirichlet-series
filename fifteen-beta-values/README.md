# At least one of β(4), β(6), …, β(32) is irrational

twinheterodox; prepared with Codex; 11 November 2026

- [Canonical PDF](output/pdf/fifteen-beta-values.pdf)
- [LaTeX source](paper/fifteen-beta-values.tex)

The paper proves an irrational member of a set of fifteen even Dirichlet
beta values, improving Krisman's seventeen-value set through beta(36).
The new step is a denominator refinement: a pole alone in its residue
class has integral principal parts, and a zero identity avoids its
potential contribution to the rational constant's denominator. Only
repeated pole classes enter the large-prime cost.

The paper gives one complete proof with parameters r=3/4 and base index
N=96. It includes an isolated-pole example, the exact arithmetic and
phase bounds, and a nonzero seed transferred to infinitely many indices
by prime dilation. Appendix A supplies the small-prime estimates.

## Lean

Lean 4.36.0 with Mathlib verifies Theorem 1.1. The proof checks nonvanishing modulo 61 after rescaling and uses a sufficient arithmetic bound of 8.39. The [pinned Lean supplement](https://github.com/twinheterodox/dirichlet-series/blob/e35f4b596bd2cbba023a3daa67de425d55af6dba/fifteen-beta-values/lean/README.md) includes the statements, proofs and build instructions.

## Build

From the repository root, with LaTeX and Poppler installed:

```sh
python3 -B fifteen-beta-values/tools/build_paper.py
```

The build writes the canonical PDF and [`paper/build-record.json`](paper/build-record.json). It
rejects unresolved references and overfull boxes. Temporary files go
under build/ and are ignored by Git.

## Check

```sh
python3 -B fifteen-beta-values/checks/run_checks.py
```

See [`checks/README.md`](checks/README.md) for scope, optional dependencies and the command
that also regenerates the truncated-product seed calculation.

## Preparation and review

The denominator insight and fifteen-value conclusion were obtained
separately in two Codex research sessions using GPT-6-Astra max and
public sources, without access to each other's unpublished work. This
manuscript uses one parameter choice and incorporates the simpler
polynomial maximum argument developed in the second session.

An independent audit reported on 11 November 2026 found no mathematical
error or gap affecting the theorem and independently reproduced all
three computational inputs. Its report and the hashes of the audited
14-page version are in [`review/independent-audit-2026-11-11.txt`](review/independent-audit-2026-11-11.txt) and
[`review/independent-audit-2026-11-11.json`](review/independent-audit-2026-11-11.json). The auditor's unchanged programs
and numerical results are in [`checks/independent-audit/`](checks/independent-audit).

The current PDF adds an audit note and explanations of the pole-block
residue counts and the two odd-product lengths, and explains the integer
contradiction and the arithmetic integral before their machinery. These
later edits and their validation are recorded in
[`review/audit-response-2026-11-11.json`](review/audit-response-2026-11-11.json) and
[`review/exposition-update-2026-11-11.json`](review/exposition-update-2026-11-11.json).
Final source and PDF consistency checks are recorded in
[`review/publication-preparation-2026-11-11.json`](review/publication-preparation-2026-11-11.json).
The original internal review remains in [`review/assembly-review.json`](review/assembly-review.json)
with its historical scope. The independent audit accepts the stated
classical inputs; it is not formal verification or a priority assessment.

Sources, versions, checksums and actual reading scopes are recorded in
[`sources/reading-record.json`](sources/reading-record.json). Third-party PDFs are not redistributed.
