"""Cross-check the printed table with polynomial arithmetic in python-flint."""

from itertools import combinations
from math import factorial

from flint import nmod_poly


def product_tree(factors):
    while len(factors) > 1:
        paired = [left * right for left, right in zip(factors[::2], factors[1::2])]
        if len(factors) % 2:
            paired.append(factors[-1])
        factors = paired
    return factors[0]


def check(prime, zero_bound):
    # Use the original denominator exponents even at the central pole.
    # The Taylor coefficients of the numerator account for its zero there.
    addresses = range(481)
    centers = [480 - 2 * a for a in addresses]
    depths = (*range(1, 9), *range(10, 47, 2))
    orders = [8 + sum(3 * k <= a <= 480 - 3 * k for k in depths) for a in addresses]
    x = nmod_poly([0, 1], prime)
    numerator = x * product_tree([x - z for z in range(-zero_bound, zero_bound + 1, 2)]) ** 3
    denominator = product_tree([(x - c) ** r for c, r in zip(centers, orders)])
    assert numerator.degree() == 1 + 3 * (zero_bound + 1)
    assert denominator.degree() == 13427

    signed = {q: [0] * (35 * q + 1) for q in (1, 2, 3)}
    for a, (center, order) in enumerate(zip(centers, orders)):
        local_den = denominator.compose(x + center)
        assert not local_den.truncate(order) and local_den[order]
        precision = 3 * order
        den_unit = local_den.right_shift(order).truncate(precision)
        local_num = numerator.compose(x + center).truncate(precision)
        series = (local_num * den_unit.inverse_series_trunc(precision)).truncate(precision)
        for q, coefficients in signed.items():
            size = q * order
            power = series.pow_trunc(q, size)
            for i in range(1, size + 1):
                coefficients[i] += (-1) ** a * int(power[size - i])

    polys = []
    for coefficients in signed.values():
        assert all(c % prime == 0 for c in coefficients[1::2])
        row = [coefficients[i] * pow(factorial(i - 1), -1, prime) % prime
               for i in range(2, len(coefficients), 2)]
        polys.append(nmod_poly(row, prime))

    degrees = tuple(poly.degree() for poly in polys)
    assert degrees == (16, 34, 51)
    constants = (int(polys[0][0]), int(polys[1][0]))
    assert all(constants)
    residues = []
    pairs = list(combinations(polys, 2))
    pairs.append((polys[0], x * polys[1]))
    for first, second in pairs:
        gcd, u, v = first.xgcd(second)
        assert gcd == 1 and u * first + v * second == 1
        assert u.degree() < second.degree() and v.degree() < first.degree()
        residues.append(int(first.resultant(second)))
    return degrees, constants, tuple(residues[:3]), residues[3]


if __name__ == "__main__":
    print("odd-zero bound | prime | degrees | constants (1,2) | resultants (1,2), (1,3), (2,3) | Res(P1,X P2)")
    for prime in (10007, 10009):
        for bound in (1601, 1599):
            print(bound, prime, *check(prime, bound), sep=" | ")
