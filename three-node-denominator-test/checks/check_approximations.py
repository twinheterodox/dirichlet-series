"""Verify the three-node denominator test for approximations to beta(4).

Run python3 checks/check_approximations.py from the addendum directory.
Pass --exact 1 to print the first parameter and reduced fraction.
"""

import argparse
import hashlib
import json
from math import comb, isqrt, prod

from flint import arb, ctx, fmpq, fmpz


def chi(k):
    return (0, 1, 0, -1)[k % 4]


def left(b):
    # Coefficients of (1-9z)(1-27z)(1+110z/3+b*z^2).
    return {1: 1, 3: fmpq(2, 3), 9: b - 1077, 27: 8910 - 36*b, 81: 243*b}


RIGHT = {1: 1, 5: -125}


def tensor(left_coeffs, right_coeffs):
    # The two sets of divisors are coprime and all products are distinct.
    return {d*e: a*b for d, a in left_coeffs.items() for e, b in right_coeffs.items()}


def scaled_sum(coeffs, values):
    return sum((a * values[d] for d, a in coeffs.items()), fmpq(0))


def euler_numbers(count):
    # (cosh t)(sech t)=1 determines the even Euler numbers E_{2j}.
    numbers = [fmpz(1)]
    for j in range(1, count):
        numbers.append(-sum(comb(2*j, 2*i) * numbers[i] for i in range(j)))
    return numbers


def truncated_tail(s, d, n, numbers):
    x = fmpq(d*d, n*n)
    value = fmpq(0)
    for j in reversed(range(len(numbers))):
        value = value*x + numbers[j]*comb(s + 2*j - 1, s - 1)
    return value


def choose_parameter(j):
    n = 1620*j
    numbers = euler_numbers(3*j)
    left_keys = left(0).keys()
    products = tensor(left(0), RIGHT).keys()
    z2 = {d: truncated_tail(2, d, n, numbers) for d in products}
    z3 = {d: truncated_tail(3, d, n, numbers) for d in left_keys | RIGHT.keys()}
    z4 = truncated_tail(4, 1, n, numbers)

    def residual(b):
        f = left(b)
        return (scaled_sum(f, z3) * scaled_sum(RIGHT, z3)
                - z4 * scaled_sum(tensor(f, RIGHT), z2))

    intercept = residual(0)
    slope = residual(1) - intercept
    if not slope:
        raise ArithmeticError(f"Zero slope at J={j}")
    exact_target = -intercept/slope
    assert residual(exact_target) == 0
    scale = fmpz(2)**((n + 63)//64)
    return fmpq((exact_target.p * scale * 2 + exact_target.q)//(2*exact_target.q), scale)


def odd_segment(s, first, end):
    """Sum at odd k=2j+1 for first <= j < end, using balanced additions."""
    if end - first <= 32:
        return sum((fmpq((-1)**j, (2*j + 1)**s) for j in range(first, end)), fmpq(0))
    mid = (first + end)//2
    return odd_segment(s, first, mid) + odd_segment(s, mid, end)


def prefixes(s, cutoffs):
    result = {}
    partial = fmpq(0)
    start = 0
    for k in sorted(set(cutoffs)):
        end = (k + 1)//2
        partial += odd_segment(s, start, end)
        result[k] = partial
        start = end
    return result


def root_from_moments(moment4, moment3_f, moment3_g, moment2_fg):
    if not moment2_fg:
        raise ArithmeticError("The determinant has zero linear coefficient")
    return moment4 - moment3_f * moment3_g / moment2_fg


def dilated_root(n, b, sums):
    f = left(b)

    def moment(s, coeffs):
        return sum((a * sums[s][n//d] / d**s for d, a in coeffs.items()), fmpq(0))

    return root_from_moments(sums[4][n], moment(3, f), moment(3, RIGHT),
                             moment(2, tensor(f, RIGHT)))


def direct_moments(n, b):
    f = left(b)
    moments = [fmpq(0) for _ in range(4)]
    for k in range(1, n+1, 2):
        fk = sum(chi(d)*a for d, a in f.items() if k % d == 0)
        gk = sum(chi(d)*a for d, a in RIGHT.items() if k % d == 0)
        for i, (s, weight) in enumerate(((4, 1), (3, fk), (3, gk), (2, fk*gk))):
            moments[i] += fmpq(chi(k), k**s) * weight
    return moments


def primes_through(n):
    sieve = bytearray(b"\x01")*(n+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00"*((n-p*p)//p+1)
    return [p for p in range(2, n+1) if sieve[p]]


def check_prime_intervals(n, root, primes, local_data, check_residues):
    fourth_power_primes = []
    upper_primes = []
    residues_checked = 0
    for p in primes:
        if not n // 7 < p <= n:
            continue
        w, small_root = local_data[n//p]
        if w.p % p == 0 or w.q % p == 0:
            continue
        if check_residues:
            difference = p**4 * root - chi(p) * small_root
            assert difference.q % p != 0 and difference.p % (p*p) == 0
            residues_checked += 1
        if small_root == 0:
            upper_primes.append(p)
        elif small_root.p % p != 0:
            fourth_power_primes.append(p)

    q = root.q
    block = fmpz(prod(fourth_power_primes))
    upper_block = fmpz(prod(upper_primes))
    assert q % block**4 == 0 and (q//block**4).gcd(block) == 1
    rem = q // q.gcd(upper_block)
    rem //= rem.gcd(upper_block)
    assert rem.gcd(upper_block) == 1
    return len(fourth_power_primes), len(upper_primes), residues_checked


def results(levels, exact):
    limits = [1620*j for j in levels]
    divisors = {2: tensor(left(0), RIGHT).keys(), 3: left(0).keys() | RIGHT.keys(), 4: [1]}
    sums = {s: prefixes(s, [n//d for n in limits for d in ds]) for s, ds in divisors.items()}
    primes = primes_through(max(limits))
    ctx.prec = 256 + max(limits)//90
    beta4 = (arb(4).zeta(arb(1)/4) - arb(4).zeta(arb(3)/4))/256
    # The parameter first occurs at divisor 9, after all these prefixes.
    prefix = {m: direct_moments(m, 0) for m in range(1, 7)}
    local_data = {m: (row[3], root_from_moments(*row)) for m, row in prefix.items()}
    s, u, v, w = prefix[3]
    assert w == fmpq(26, 27) and u/s == 1 and v/s == fmpq(39, 40)
    assert local_data[1] == (1, 0) and local_data[3][1] == 0
    assert local_data[5] == (fmpq(-2698, 675), fmpq(99356, 101175))
    # Change u_5 to its earlier signed mean 1, holding v_5 = -620.
    weight = fmpq(1, 625)
    modified_w = w - 620*weight
    assert modified_w == fmpq(-98, 3375)
    assert root_from_moments(s + weight, u + weight, v - 620*weight, modified_w) == 0
    for j, n in zip(levels, limits):
        b = choose_parameter(j)
        root = dilated_root(n, b, sums)
        if j <= 2:
            assert root == root_from_moments(*direct_moments(n, b))
        q = root.q
        fourth, upper, residues = check_prime_intervals(n, root, primes, local_data, j <= 2)
        error = arb(root) - beta4
        assert not error.contains(0)
        if exact:
            print(f"J={j}\nb={b}\na={root.p}\nq={q}")
            continue
        denominator_text = str(q)
        yield {
            "J": j, "N": n, "even_Taylor_terms": 3*j, "b": arb(b).str(15),
            "q_bits": q.bit_length(), "q_digits": len(denominator_text),
            "q_decimal_sha256": hashlib.sha256(denominator_text.encode("ascii")).hexdigest(),
            "absolute_error": abs(error).str(15),
            "log_q_over_N": (arb(q).log()/n).str(12),
            "minus_log_abs_error_over_N": (-abs(error).log()/n).str(12),
            "sign_root_minus_beta": 1 if error > 0 else -1,
            "log10_q_times_abs_error": (abs(q*error).log()/arb(10).log()).str(14),
            "tested_fourth_power_primes": fourth, "tested_upper_primes": upper,
            "congruences_checked_mod_p_squared": residues
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", type=int, nargs="*", default=[1, 2, 4, 8, 16, 32, 64])
    parser.add_argument("--exact", action="store_true", help="print exact rational data")
    args = parser.parse_args()
    if not args.levels or min(args.levels) < 1:
        parser.error("J must be positive")
    for record in results(args.levels, args.exact):
        print(json.dumps(record), flush=True)
