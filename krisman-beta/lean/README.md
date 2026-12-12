# Arithmetic and size estimates for the beta kernel

This package contains the part of [Shawn Krisman’s Lean proof](https://github.com/telaviv/beta-irrationality/tree/f8df497467901e09fa497553f00d8ffa4480a46d)
needed for the [powered kernel paper](../../powered-beta-kernels/lean/).
The source is the v1.0 release accompanying [Hexagon 2610.00285v2](https://hexagonmath.org/2610.00285v2).
The [upstream license](LICENSE) is Apache 2.0. The adaptation and integration
are by twinheterodox, prepared with Codex.

## Scope

- [Prime sums](BetaIrrational/I3/Glue/Sharp.lean) and [pointwise bounds](BetaIrrational/I3/Glue/CertPoint.lean) control the arithmetic contribution.
- [Integrality](BetaIrrational/I3/Arith/Integrality.lean) and [partial fractions](BetaIrrational/I3/Concrete/Expansion.lean) supply the coefficient estimates.
- [Real-axis estimates](BetaIrrational/I3/Size/Main.lean) bound the kernel beyond its initial zero run.

The powered-kernel proof uses these estimates to construct its own linear forms. It does not assume an irrationality theorem from the upstream paper.

## Changes from v1.0

The port uses Lean and Mathlib 4.36.0 and the Lean module system. It adapts
valuation and power-series proofs to the current Mathlib interfaces, uses
Mathlib’s Chebyshev form of the prime number theorem, and removes the
alternative runtime implementations from the certificate code. The
numerical proofs use kernel reduction. Unrelated modules from the original
project are omitted. Each adapted file is marked in its header.

## Build

From this directory run

```sh
lake exe cache get
lake build BetaIrrational
```

The [powered kernel project](../../powered-beta-kernels/lean/PoweredBeta/Bound/Integral.lean)
checks its own interval certificate. The port retains some upstream
linter and deprecation warnings. These include names such as `if_pos`
that have newer Mathlib spellings.
