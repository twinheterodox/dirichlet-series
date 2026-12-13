"""Recompute the two kernel certificates from their linear factors (Python 3.8+)."""

from itertools import combinations
from math import factorial, isqrt


N = 480
KAPPAS = (*range(1, 9), *range(10, 47, 2))
POWERS = (1, 2, 3)
PAIRS = tuple(combinations(POWERS, 2))
MAX_ORDER = 35 * max(POWERS)
MAX_DISTANCE = N + 1601
EXPECTED = {
    (1601, 10007): ((351, 2099), (4016, 5228, 4022)),
    (1599, 10007): ((1642, 7637), (7808, 4627, 5019)),
    (1601, 10009): ((2112, 1542), (248, 454, 9231)),
    (1599, 10009): ((367, 2563), (4002, 8794, 7130)),
}


def factor_blocks(zero_bound):
    """Each (w, e) means the product of (x-u)^e for u=-w,-w+2,...,w."""
    return [(0, 1), (zero_bound, 3), (N, -8)] + [
        (N - 6 * kappa, -1) for kappa in KAPPAS
    ]


def prefix_tables(prime):
    """Prefix products and reciprocal-power sums for each parity, skipping zero."""
    distances = range(-MAX_DISTANCE, MAX_DISTANCE + 1)
    entries = len(distances) + 2
    products = [1] * entries
    inverses = [pow(d, -1, prime) if d else 0 for d in distances]
    for i, d in enumerate(distances, start=2):
        products[i] = products[i - 2] * (d or 1) % prime

    sums = []
    powers = inverses
    for _ in range(1, MAX_ORDER):
        prefix = [0] * entries
        for i, value in enumerate(powers, start=2):
            prefix[i] = (prefix[i - 2] + value) % prime
        sums.append(prefix)
        powers = [a * b % prime for a, b in zip(powers, inverses)]
    return products, sums


def pole_data(center, blocks, tables, prime):
    """Remove the pole, then compute the unit's value and logarithmic derivative."""
    products, sums = tables
    offset = MAX_DISTANCE + 2
    order = 0
    leading = 1
    ranges = []
    for width, exponent in blocks:
        if abs(center) <= width and (center - width) % 2 == 0:
            order -= exponent
        before = offset + center - width - 2
        end = offset + center + width
        ranges.append((before, end, exponent))
        block_product = products[end] * pow(products[before], -1, prime) % prime
        leading = leading * pow(block_product, exponent, prime) % prime

    log_derivative = [0]  # entry k is the coefficient of z^(k-1) in U'/U
    for k in range(1, max(POWERS) * order):
        prefix = sums[k - 1]
        power_sum = sum(e * (prefix[end] - prefix[before]) for before, end, e in ranges)
        log_derivative.append((power_sum if k % 2 else -power_sum) % prime)
    return order, leading, log_derivative


def unit_coefficients(order, leading, log_derivative, q, inverses, prime):
    """The coefficients of U(z)^q needed in the principal part of the q-th power."""
    coeffs = [pow(leading, q, prime)]
    for j in range(1, q * order):
        total = sum(log_derivative[k] * coeffs[j - k] for k in range(1, j + 1))
        coeffs.append(q * inverses[j] * total % prime)
    return coeffs


def value_at(x, blocks, prime):
    value = 1
    for width, exponent in blocks:
        for root in range(-width, width + 1, 2):
            value = value * pow(x - root, exponent, prime) % prime
    return value


def coefficient_polynomials(zero_bound, prime, tables):
    blocks = factor_blocks(zero_bound)
    inverses = [0] + [pow(k, -1, prime) for k in range(1, MAX_ORDER + 1)]
    signed = {q: [0] * (35 * q + 1) for q in POWERS}
    probe = 5000
    reconstructed = dict.fromkeys(POWERS, 0)
    for a in range(N + 1):
        center = N - 2 * a
        order, leading, log_derivative = pole_data(center, blocks, tables, prime)
        reciprocal = pow(probe - center, -1, prime)
        sign = (-1) ** a
        for q in POWERS:
            coeffs = unit_coefficients(order, leading, log_derivative, q, inverses, prime)
            principal_part = 0
            for j, coeff in enumerate(coeffs):
                i = q * order - j
                signed[q][i] += sign * coeff
                principal_part = (principal_part * reciprocal + coeff) % prime
            reconstructed[q] += principal_part * reciprocal

    direct = value_at(probe, blocks, prime)
    polys = {}
    for q, residues in signed.items():
        assert reconstructed[q] % prime == pow(direct, q, prime)
        assert all(c % prime == 0 for c in residues[1::2])
        polys[q] = [
            residues[i] * pow(factorial(i - 1), -1, prime) % prime
            for i in range(2, len(residues), 2)
        ]
        assert polys[q][-1] != 0
    return polys


def determinant(matrix, prime):
    result = 1
    for col in range(len(matrix)):
        pivot = next((i for i in range(col, len(matrix)) if matrix[i][col] % prime), None)
        if pivot is None:
            return 0
        if pivot != col:
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            result = -result
        value = matrix[col][col] % prime
        result = result * value % prime
        inverse = pow(value, -1, prime)
        for row in matrix[col + 1:]:
            scale = row[col] * inverse % prime
            if scale:
                for j in range(col, len(row)):
                    row[j] = (row[j] - scale * matrix[col][j]) % prime
    return result


def resultant(first, second, prime):
    """Sylvester determinant in descending coefficient order."""
    rows = []
    for poly, count in ((first, len(second) - 1), (second, len(first) - 1)):
        for shift in range(count):
            rows.append([0] * shift + poly[::-1] + [0] * (count - shift - 1))
    return determinant(rows, prime)


def main():
    print("odd-zero bound | prime | degrees | constants (1,2) | resultants (1,2), (1,3), (2,3) | Res(P1,X P2)")
    for prime in (10007, 10009):
        assert all(prime % d for d in range(2, isqrt(prime) + 1))
        tables = prefix_tables(prime)
        for zero_bound in (1601, 1599):
            polys = coefficient_polynomials(zero_bound, prime, tables)
            degrees = tuple(len(polys[q]) - 1 for q in POWERS)
            constants = (polys[1][0], polys[2][0])
            resultants = tuple(resultant(polys[i], polys[j], prime) for i, j in PAIRS)
            assert degrees == (16, 34, 51)
            assert (constants, resultants) == EXPECTED[zero_bound, prime]
            # Starting at derivatives two and four leaves rows P1 and X P2
            # after the zero Catalan coordinate is removed.
            shifted_resultant = resultant(polys[1], [0] + polys[2], prime)
            assert shifted_resultant != 0
            assert shifted_resultant == constants[0] * resultants[0] % prime
            print(zero_bound, prime, degrees, constants, resultants, shifted_resultant, sep=" | ")


if __name__ == "__main__":
    main()

