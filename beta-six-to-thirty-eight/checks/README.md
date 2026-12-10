# Verification of the beta intervals

Run from the paper directory with Python 3 and python-flint (tested with
python-flint 0.9.0). The single command is

```sh
python3 -B checks/verify.py
```

1. The seed at derivative order 4 and maximum pole order 34 is computed
   in rational arithmetic and compared entry by entry with the 18 × 20
   matrix in [`seed-certificates.json`](seed-certificates.json). Its first 18 columns are nonsingular.
   [`check_seed_and_bounds.py`](check_seed_and_bounds.py) recomputes the entries over three finite fields.
   [`independent_determinant_seed.py`](independent_determinant_seed.py) expands at each pole directly and checks
   the residues at two primes and the final logarithm comparison.

2. [`certify_arithmetic.py`](certify_arithmetic.py) checks all 53,734 saved integer prices and their
   lower bounds against the fixed profile. The rational odd-prime bound
   after the small-prime allowance is −153.513532850211. To replay just
   this calculation with the Python standard library, run

   ```sh
   python3 -B checks/certify_arithmetic.py checks/profile38.json --verify checks/profile38-arith-r4.json.gz
   ```

   [`check_residues.py`](check_residues.py) separately compares 45,276 finite residue counts with
   their bounding boxes. The argument in the paper converts the systematic
   box bounds to an asymptotic estimate.

3. [`certify_analytic.py`](certify_analytic.py) covers the contour with outward-rounded Arb intervals
   at all 25 interpolation knots. [`verify.py`](verify.py) runs it in a temporary directory,
   reads the recomputed rational upper bounds and verifies the final margin
   exceeds 2.8126915. The floating-point heights in [`profile38-envelope.json`](profile38-envelope.json)
   belong to the initial proposal. Only the certificate inequalities count.

4. [`single_form_certificate.py`](single_form_certificate.py) verifies the independent upper endpoint 54
   using the Python standard library. It verifies the phase by Descartes'
   rule and rational logarithm intervals, reconstructs the trimmed rational
   function in two finite fields, and bounds the odd-prime integral on
   244,249 cells. [`verify.py`](verify.py) compares its result with [`single-form-check.json`](single-form-check.json).

The tested inputs and all the witnesses are distributed here. The software
adapted from Shawn Krisman's fourth-section arithmetic calculation is
identified in [`certify_arithmetic.py`](certify_arithmetic.py). See [`NOTICE-upstream.txt`](NOTICE-upstream.txt) and the
repository [`LICENSE`](../../LICENSE) for the upstream Apache and MIT notices.
