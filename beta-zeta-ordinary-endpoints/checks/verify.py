"""Finite checks of the path identities. Requires Python 3 and mpmath."""
from fractions import Fraction as Q
from math import prod
from itertools import product
import mpmath as mp


def weights(k, first=0):
    """Interpolate at 1/4 using k consecutive windings."""
    nodes = range(first, first+k)
    return [prod(((Q(1, 4) - h) / (m - h) for h in nodes if h != m), start=Q(1))
            for m in nodes]


def exact():
    count = 0
    for k in range(1, 41):
        for first in (0, 1):
            coeffs = weights(k, first)
            assert len(coeffs) == k
            nodes = range(first, first+k)
            # Subtracting the monic node polynomial from (t-1/4)^k
            # leaves a polynomial of degree below k with the same samples.
            residual = -prod(Q(1, 4)-m for m in nodes)
            assert residual != 0
            for j in range(k+1):
                actual = sum(c*(m-Q(1, 4))**j for m, c in zip(nodes, coeffs))
                expected = residual if j == k else int(j == 0)
                assert actual == expected, (k, first, j)
                count += 1
    assert weights(1) == [Q(1)]
    assert weights(2) == [Q(3, 4), Q(1, 4)]
    assert weights(3) == [Q(21, 32), Q(7, 16), -Q(3, 32)]
    assert sum(c*(m-Q(1, 4))**2 / 2 for m, c in enumerate(weights(2))) == Q(3, 32)
    print(f"Passed {count} exact interpolation identities through length 40.")


def check_words():
    def multiply(left, right, k):
        return left + right if len(left) + len(right) <= k else None

    # The left and right corrections all contain at least one b. This
    # enumerates which basis vectors can reach a^(k-1)b modulo J^2
    # after multiplying by one extra word with a b, before restriction.
    cases = 0
    discarded = 0
    for k in range(1, 10):
        target = 'a' * (k-1) + 'b'
        top = 'a' * k
        assert multiply('', top, k) == multiply(top, '', k) == top
        for j in range(1, k+1):
            for r in map(''.join, product('ab', repeat=j)):
                if 'b' in r:
                    assert multiply(top, r, k) is None and multiply(r, top, k) is None
                    discarded += 1
        for j in range(k):
            for w in map(''.join, product('ab', repeat=j)):
                for r in map(''.join, product('ab', repeat=k-j)):
                    if 'b' not in r:
                        continue
                    if multiply(w, r, k) == target or multiply(r, w, k) == target:
                        assert w == 'a'*j
                    cases += 1
        if k >= 2:
            assert ('a'*(k-1)) + 'b' == target
    print(f"Passed {cases} word multiplication checks through length 9.")
    print(f"Checked both sides of the top word against {discarded} nonconstant multipliers.")


def quad(k, m):
    # Logarithmic coordinate s along the path, z = -exp(s).
    # Integrating the outer k-1 copies of ds first gives a simplex
    # of signed volume (last-s)^(k-1)/(k-1)!.
    last = (m - mp.mpf('0.25')) * 2*mp.pi*mp.j
    inner = -mp.log(2)
    breaks = max(1,4*m-1)
    nodes = [0] + [inner + j*last/breaks for j in range(breaks+1)] + [last]
    def integrand(s):
        z = -mp.exp(s)
        return z/(1-z) * (last-s)**(k-1) / mp.factorial(k-1)
    assert abs(-mp.exp(last) - mp.j) < mp.mpf('1e-48')
    return mp.quad(integrand, nodes, method='gauss-legendre')


def check_paths():
    mp.mp.dps = 55
    def near(x, y):
        if abs(x-y) >= mp.mpf('1e-38'):
            raise AssertionError((x, y))
    calls = 0
    combined = {}
    for k in range(1, 8):
        target = mp.polylog(k,mp.j) - mp.polylog(k,-1)
        if k == 1:
            near(target, mp.log(2)/2 + mp.j * mp.pi/4)
        else:
            # Independently compute beta by residues 1 and 3 modulo 4.
            beta = (mp.zeta(k,mp.mpf('.25')) - mp.zeta(k,mp.mpf('.75')))/4**k
            near(target, (1-mp.power(2,-k))*(1-mp.power(2,1-k))*mp.zeta(k) + mp.j*beta)
        data = []
        for m in range(k+1):
            x = quad(k,m)
            data.append(x)
            d = 2*mp.pi*mp.j * (m - mp.mpf('.25'))
            rhs = mp.polylog(k,mp.j) - sum(mp.polylog(j,-1)*d**(k-j)/mp.factorial(k-j)
                                         for j in range(1,k+1))
            near(x,rhs)
            calls += 1
        for first in (0, 1):
            value = sum(data[m]*c.numerator/c.denominator
                        for m, c in enumerate(weights(k, first), start=first))
            near(value, target)
            combined[k, first] = value
        if k == 2:
            near((3*data[0]+data[1])/4, mp.pi**2/16 + mp.j*mp.catalan)
        if k == 3:
            near(target, 21*mp.zeta(3)/32 + mp.j*mp.pi**3/32)
    for first in (0, 1):
        catalan = (combined[2, first] - mp.pi**2/16) / mp.j
        apery = (combined[3, first] - mp.j*mp.pi**3/32) * 32/21
        near(catalan/apery, mp.catalan/mp.zeta(3))
    print(f"Passed {calls} path integrals and {len(combined)} combinations through length 7.")
    print("Recovered G/zeta(3) from both sets of paths.")
    print("Numerical comparisons used 55 decimal digits and absolute tolerance 1e-38.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so the exact checks are active.')
    exact()
    check_words()
    check_paths()
