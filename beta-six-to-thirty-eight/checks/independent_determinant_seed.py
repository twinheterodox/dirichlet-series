"""Reconstruct both poles at the fourth-derivative seed over two prime fields.

This uses direct polynomial division at each pole and the original finite
correction sums. Neither reflection symmetry nor the seed checker's rational
row simplification is needed. Run with a Python that has python-flint.
"""
from hashlib import sha256
import json
from fractions import Fraction
from math import comb
from pathlib import Path
from flint import nmod_mat


def coefficients_at_pole(degree, pole, modulus):
    # W(z) = z^(2j+5) (z²-4)^5 / (z²-1)^34. Substitute z=pole+v,
    # clear v^34, and match coefficients through v^33.
    numerator = [0] * 34
    for k in range(6):
        power = degree + 2*k
        scale = comb(5,k) * (-4)**(5-k)
        for i in range(min(power+1, 34)):
            numerator[i] += scale * comb(power,i) * pole**(power-i)
    denominator = [comb(34,i) * (2*pole)**(34-i) for i in range(34)]
    inv = pow(denominator[0], -1, modulus)
    quotient = []
    for i, coeff in enumerate(numerator):
        correction = sum(denominator[i-k] * q for k,q in enumerate(quotient))
        quotient.append((coeff-correction) * inv % modulus)
    return {l: quotient[34-l] for l in range(1,35)}


def seed_determinant(p):
    columns = []
    for j in range(18):
        rat = 0
        betas = {s: 0 for s in range(6,39,2)}
        for pole in (-1,1):
            theta = coefficients_at_pole(2*j+5, pole, p)
            c = (pole-1)//2
            for l, coefficient in theta.items():
                s = l+4
                coefficient *= comb(s-1,4) * 16
                for m in range(c+1,2):
                    rat -= coefficient * (-1)**m * pow(2*m-pole, -s, p)
                if s in betas:
                    betas[s] += coefficient * (-1)**(c+1)
        columns.append([rat % p]+[v % p for v in betas.values()])
    return int(nmod_mat(columns,p).det())


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    margin = json.loads((root/'profile38-margin.json').read_text())
    for name, expected in margin['sha256'].items():
        assert sha256((root/name).read_bytes()).hexdigest() == expected
    for p, expected in [(1000000007,91480286), (1000000009,876815219)]:
        det = seed_determinant(p)
        assert det == expected, (p,det)
        print(f'18 by 18 seed minor modulo {p}: {det}')
    # 2*atanh(1/3)=log(2); bound the tail by a geometric series.
    x = Fraction(1,3)
    n = 50
    log2_upper = 2*sum(x**(2*k+1)/(2*k+1) for k in range(n))
    log2_upper += 2*x**(2*n+1)/((2*n+1)*(1-x*x))
    lower = Fraction(margin['odd_lower'])-94*log2_upper-Fraction(margin['analytic_upper'])
    assert lower > Fraction(28126915967,10**10)
    print('The certified determinant margin exceeds 2.8126915967.')
