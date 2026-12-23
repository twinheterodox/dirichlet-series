# One of β(6), β(8), …, β(38) is irrational

twinheterodox
Prepared with Codex

Theorem 1 locates an irrational even Dirichlet beta value among the 17
indices 6, 8, …, 38. The earlier interval beginning at 6 ended at 66.
The Appendix gives a separate single-form proof with endpoint 54.

[Goel’s later Theorem 1.1](https://hexagonmath.org/2612.01631v1) would
make every value in both lists transcendental. The revised introduction
explains the character and parity conditions. Our bounds use neither
that preprint nor its period-theoretic inputs.

Read [`output/pdf/beta-six-to-thirty-eight.pdf`](output/pdf/beta-six-to-thirty-eight.pdf).
The editable source is [`paper/beta-six-to-thirty-eight.tex`](paper/beta-six-to-thirty-eight.tex). Its two
included files contain the determinant proof and the single-form proof.
The reference and source-reading records are in [`sources/`](sources).

## Lean formalization

[Hexagon 2612.01145v1](https://hexagonmath.org/2612.01145v1) · [Pinned Lean proof](https://github.com/twinheterodox/dirichlet-series/blob/436d89afb79443ab3d6d9af693c3fb646a178fda/beta-six-to-thirty-eight/lean/README.md) · [Statements](lean/Beta38Challenge.lean)

Lean proves Theorem 1 from the alternating series. The same witness gives
the endpoint 54 by inclusion. The [build guide](lean/README.md) explains
the certificates and the scope of the proof.

## Reproduce the paper and checks

From this directory, to rebuild the PDF, run

```sh
python3 -B tools/build_paper.py
```

The build uses pdfLaTeX and pdfinfo. It records the engine, input and PDF
hashes and page count in [`paper/build-record.json`](paper/build-record.json). To replay the arithmetic
and contour certificates, use Python with python-flint installed and run

```sh
python3 -B checks/verify.py
```

See [`checks/README.md`](checks/README.md) for replay details, computational dependencies and
scope. The paper uses Krisman's and Davidson's written determinant arguments
and the cited binary-form theorem. The companion scripts verify the finite
calculations. Project-owned material is licensed under the repository's
Apache License 2.0. The arithmetic checker includes adapted code carrying
the upstream notices in [`checks/NOTICE-upstream.txt`](checks/NOTICE-upstream.txt).
