"""Exact external check of the hypotheses for the two fixed kernels.

Run with Python 3 and python-flint 0.9.0. All coefficients are rational
until the two primitive integer polynomials are reduced modulo 10007.
"""
from math import factorial
from multiprocessing import Pool

from flint import ctx, fmpq, fmpq_poly, fmpq_series, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])
POLES = range(481)
KAPPAS = [*range(1, 9), *range(10, 47, 2)]
B = [8 + sum(3*k <= min(a, 480-a) for k in KAPPAS) for a in POLES]
ZEROS = range(-1041, 561)
assert sum(B) == 13427 and 3*len(ZEROS) == 4806


def product(factors, precision):
    """Multiply in a balanced tree modulo X^precision."""
    xs = list(factors)
    while len(xs) > 1:
        pairs = zip(xs[::2], xs[1::2])
        even = 2*(len(xs)//2)
        xs = [(a*b).truncate(precision) for a, b in pairs] + xs[even:]
    return xs[0]


def principal_parts(a):
    """First calculate the series in z = 2t + 2a + 1, then undo the scaling."""
    n = 2*B[a]
    ctx.cap = n
    zeros = product((X-(2*l+2*a+1) for l in ZEROS), n)
    num = ((X+480-2*a)*zeros.pow_trunc(3, n)).truncate(n)
    den = product(((X+2*(b-a))**B[b] for b in POLES if a != b), n)
    h = fmpq_series(num.coeffs()) / fmpq_series(den.coeffs())
    # 8621 comes from 13427 - 4806. The i-th pole contributes a further 2^(-i).
    return [[2**(8621*q-i)*series[B[a]*q-i] for i in range(1, B[a]*q+1)]
            for q, series in ((1, h), (2, h*h))]


def check(a):
    """Verify the local congruences directly in w = t + a + 1/2."""
    coeffs = principal_parts(a)
    n = 2*B[a]
    zeros = product((2*X-2*(a+l)-1 for l in ZEROS), n)
    num = ((2*X+480-2*a)*zeros.pow_trunc(3, n)).truncate(n)
    den = product(((X+b-a)**B[b] for b in POLES if a != b), n)
    for q, c in enumerate(coeffs, 1):
        r = q*B[a]
        assert len(c) == r <= 36*q
        # H(w) = sum c_i w^(r-i). Every unlisted c_i is zero.
        H = fmpq_poly(c[::-1])
        left = (den.pow_trunc(q, r)*H.numer()).truncate(r) * 2**(4806*q)
        assert left == num.pow_trunc(q, r)*H.denom()
    return coeffs


def check_pair(a):
    """Check reflection independently and return the signed even coefficients."""
    first = check(a)
    last = check(480-a) if a < 240 else first
    result = []
    for c, d in zip(first, last):
        assert len(c) == len(d)
        assert all(x == (-1)**i*y for i, (x, y) in enumerate(zip(c, d), 1))
        scale = (1 if a == 240 else 2)*(-1)**a
        result.append([(scale*int(x.p), int(x.q)) for x in c[1::2]])
    return result


def main():
    if not __debug__:
        raise RuntimeError("Enable assertion checking.")
    sums = [[fmpq(0)]*k for k in [17, 35]]
    with Pool(4) as pool:
        for a, rows in enumerate(pool.imap(check_pair, range(241))):
            for c, row in zip(sums, rows):
                assert len(row) <= len(c)
                for j, (u, v) in enumerate(row):
                    c[j] += fmpq(u, v)
            if a % 40 == 0:
                print("Checked through pair", a, flush=True)

    p = 10007
    polys = []
    for s, expected in zip(sums, [(1177, 4659, 7959), (8195, 6079, 8855)]):
        h = fmpq_poly([x/factorial(2*j+1) for j, x in enumerate(s)])
        A, d = h.numer(), h.denom()
        assert A.degree() == len(s)-1 and d > 0 and d*h == A
        r = nmod_poly([int(x % p) for x in A.coeffs()], p)
        assert r.degree() == A.degree()
        assert (d % p, r[0], r[A.degree()]) == expected
        polys.append(r)
        print("Degree, denominator bits, denominator residue, constant, leading",
              A.degree(), d.bit_length(), d % p, r[0], r[A.degree()], flush=True)
    res = polys[0].resultant(polys[1])
    assert int(res) == 8627
    print("Resultant modulo", p, int(res))

    # Independent cross-check against the first row of the manuscript table.
    u = pow(2, 8621, p)
    a = 1177*u*pow(4, -1, p) % p
    b = 8195*u*u*pow(4, -1, p) % p
    assert (a*351 % p, b*2099 % p) == (4659, 6079)
    assert 4016*pow(a, 34, p)*pow(b, 16, p)*pow(4, -16*34, p) % p == int(res)


if __name__ == "__main__":
    main()
