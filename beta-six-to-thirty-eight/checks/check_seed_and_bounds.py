"""Cross-check the q=34 fourth-derivative determinant seed and the final margin."""

import json
from fractions import Fraction
from math import comb
from pathlib import Path


BASE = Path(__file__).resolve().parent
PRIME = 998244353
Q = 34


def seed_column(j, p):
    # In z=1+v first expand (z^2-4)^5 in z^2, not in two translated factors.
    # Divide by (2+v)^q using the triangular system for its power series.
    denominator = [comb(Q, k) * 2 ** (Q-k) for k in range(Q)]
    coefficients = []
    inv = pow(denominator[0], -1, p)
    for n in range(Q):
        num = sum(comb(5,i) * (-4)**(5-i) * comb(5+2*j+2*i,n) for i in range(6))
        acc = sum(denominator[k] * coefficients[n-k] for k in range(1, n+1))
        coefficients.append((num-acc) * inv % p)

    rational_row = 0
    zero_at_one = 0
    beta_rows = []
    for ell in range(1, Q+1):
        term = comb(ell+3,4) * coefficients[Q-ell]
        alternating = (-1)**ell
        tail = alternating * pow(3,-ell-4,p)
        # At ±1/2 subtract the two finite tails, before using the numerator zero.
        rational_row += 16 * term * (1+alternating-tail)
        zero_at_one += term * (1-tail)
        if ell % 2 == 0:
            beta_rows.append(-32 * term % p)
    assert zero_at_one % p == 0
    return [rational_row % p, *beta_rows]


def leading_determinant(matrix, p):
    n = len(matrix)
    rows = [list(row[:n]) for row in matrix]
    value = 1
    for k in range(n):
        pivot = next(i for i in range(k,n) if rows[i][k] % p)
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            value = -value
        leading = rows[k][k]
        value = value * leading % p
        for i in range(k+1,n):
            multiplier = rows[i][k] * pow(leading,-1,p) % p
            for j in range(k+1,n):
                rows[i][j] = (rows[i][j] - multiplier*rows[k][j]) % p
    return value


def log_two_upper(terms):
    # log 2 = 2 atanh(1/3); dominate the tail by its first denominator.
    r = Fraction(1,3)
    return (2 * sum(r**(2*k+1) / (2*k+1) for k in range(terms))
            + 2 * r**(2*terms+1) / ((2*terms+1)*(1-r*r)))


if __name__ == "__main__":
    seed = next(v for v in json.loads((BASE/"seed-certificates.json").read_text())
                if (v["h"],v["q"]) == (4,Q))
    exact = [[Fraction(v) for v in row] for row in seed["matrix"]]
    for p in (PRIME, 1000000007, 1000000009):
        independent = list(zip(*(seed_column(j,p) for j in range(20))))
        reduced = [tuple(x.numerator*pow(x.denominator,-1,p) % p for x in row) for row in exact]
        assert independent == reduced
        det = leading_determinant(independent,p)
        assert det != 0
        print(f"p={p}: 360 entries agree, determinant of first 18 columns = {det}")

    margin = json.loads((BASE/"profile38-margin.json").read_text())
    odd = Fraction(margin["odd_lower"])
    analytic = Fraction(margin["analytic_upper"])
    assert odd == Fraction(-153513532850211,10**12)
    assert analytic == Fraction(-41836778158405175143574699,188894659314785808547840)
    gap = odd - 94 * log_two_upper(24) - analytic
    assert gap > Fraction(28126915,10**7)
    print("Exact lower bound for the gap exceeds 2.8126915.")
