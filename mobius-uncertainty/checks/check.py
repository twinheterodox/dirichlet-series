"""Finite tests for the support inequalities. Python 3.10+, standard library."""

from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm, prod


def check(condition, *data):
    if not condition:
        raise AssertionError(data)


def subsets(s):
    """All submasks, including zero and s."""
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s


def families(n):
    """Enumerate all nonempty subset-closed domains on up to n elements."""
    for mask in range(1, 1 << (1 << n), 2):
        faces = [s for s in range(1 << n) if mask & (1 << s)]
        if all(mask & (1 << t) for s in faces for t in subsets(s)):
            yield faces


def equality_arrays(faces, q, c0):
    """Build the predicted extremizers from all admissible partitions."""
    ground = 0
    for s in faces:
        ground |= s
    for left in subsets(ground):
        right = ground ^ left
        # The restriction map to the product is injective. Check surjectivity.
        nleft = sum((s & right) == 0 for s in faces)
        nright = sum((s & left) == 0 for s in faces)
        if nleft * nright == len(faces):
            yield tuple(0 if s & right else (c0 * (-1)**s.bit_count()) % q
                        for s in faces)


def boolean_test(n, q):
    # Clear all denominators at once, also for the empty face.
    weights = [(2, 3), (5, 2), (1, 5), (3, 7)][:n]
    den = prod(b for a, b in weights)
    wt = [prod(a if (s >> i) & 1 else b for i, (a, b) in enumerate(weights))
          for s in range(1 << n)]
    count = equal = domains = 0
    for faces in families(n):
        domains += 1
        bound = den * sum(wt[s] for s in faces)
        where = {s: j for j, s in enumerate(faces)}
        rows = [[where[t] for t in subsets(s)] for s in faces]
        for c0 in range(1, q):
            extremizers = set(equality_arrays(faces, q, c0))
            for tail in product(range(q), repeat=len(faces) - 1):
                c = (c0,) + tail
                f = [sum(c[j] for j in row) % q for row in rows]
                a = sum(wt[s] for s, t in zip(faces, c) if t)
                b = sum(wt[s] for s, t in zip(faces, f) if t)
                check(a * b >= bound, q, faces, c)
                check((a * b == bound) == (c in extremizers), q, faces, c)
                count += 1
                equal += (a * b == bound)
    print(f"Elements {n}, modulus {q}: {domains} domains, {count} inputs, "
          f"{equal} equalities")


def complements():
    # Bits 0 to 4 represent the labels 1 to 5.
    c = {0: -2, 1: 1, 2: 1, 4: 1, 8: 1, 19: -1, 28: -1}
    sums = [sum(c.get(t, 0) for t in subsets(31 ^ s)) for s in c]
    check(sums == [0] * 7, sums)
    print("Complement sums:", *sums)


def divisor_table(n):
    div = [[] for _ in range(n + 1)]
    for k in range(1, n + 1):
        for v in range(k, n + 1, k):
            div[v].append(k)
    return div


def grouping_and_sharpness():
    div = divisor_table(10000)
    # Compute the inverse of a point mass by subtracting earlier values.
    count = exact = 0
    target = [Fraction()]
    for n in range(1, 101):
        squarefree = all(n % (i*i) for i in range(2, n+1))
        target.append(target[-1] + Fraction(int(squarefree), n))
    for a in range(1, 101):
        inverse, mass = [0], Fraction()
        for v in range(1, 100 * a + 1):
            val = int(v == a) - sum(inverse[d] for d in div[v][:-1])
            inverse.append(val)
            if val:
                mass += Fraction(1, v)
            if v % a:
                check(val == 0, v, a)
                continue
            n = v // a
            check(a * mass == target[n], v, a)
            exact += 1
            expected = {j: j // gcd(j, a) for j in div[v]}
            grouped = [(d * b, b) for b in div[n] for d in div[a]
                       if gcd(a // d, b) == 1]
            check(len(grouped) == len(expected) and dict(grouped) == expected, v, a)
            count += len(grouped)
    print(f"Divisor assignments: {count}. Point-mass products: {exact}")


def boundary_decimal():
    # Machin's identity, with alternating-series bounds for arctan(1/q).
    def atan_bounds(q):
        low = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(12))
        return low, low + Fraction(1, 25*q**25)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_low, pi_high = 16*a - 4*d, 16*b - 4*c
    low, high = Fraction(43989681358, 10**11), Fraction(43989681359, 10**11)
    check(low**2 * pi_high**3 < 6 < high**2 * pi_low**3)
    print("Common constant: 0.43989681358 < sqrt(6/pi^3) < 0.43989681359")


def nonsquarefree_test():
    limit = 100
    div = divisor_table(limit**2)
    mu = [0, 1]
    for n in range(2, limit+1):
        mu.append(-sum(mu[d] for d in div[n][:-1]))
    sf = [n for n in range(1, limit+1) if mu[n]]
    identities = injections = products = 0
    for m in range(2, limit+1):
        if mu[m]:
            continue
        domain = [r for r in sf if gcd(r, m) == 1]
        images = set()
        for r in domain:
            # Both identities as coefficient vectors in the original input c.
            expanded = [d*b for d in div[m] for b in div[r]]
            check(sorted(expanded) == div[m*r], m, r)
            inverted = {i: 0 for i in expanded}
            for d in div[m]:
                for i in div[d*r]:
                    inverted[i] += mu[m//d]
            check({i: t for i, t in inverted.items() if t}
                  == {m*b: 1 for b in div[r]}, m, r)
            identities += 2
            for d in div[m]:
                check(gcd(d*r, m) == d and d*r not in images, m, d, r)
                images.add(d*r)
                injections += 1

        # Test the finite version of the extra contribution at s=2.
        # With the two signs below either c(m) or F(m) vanishes.
        # Both sets of indices are contained in [1, m*limit].
        points = set(sf) | images
        den = lcm(*points)**2
        weight = {n: den // n**2 for n in points}
        right = sum(weight[n] for n in sf) * den
        extra = sum(weight[r] for r in domain) * den
        for sign in (-1, 1):
            def coeff(i):
                if i == 1:
                    return 1
                if i == m:
                    return -1 if sign < 0 else 0
                return 0 if m % i == 0 else (3*i + m + sign) % 5 - 2

            f = {n: sum(coeff(i) for i in div[n]) for n in points}
            check(bool(coeff(m)) != bool(f[m]), m, sign)
            left = (sum(weight[n] for n in points if coeff(n))
                    * sum(weight[n] for n in points if f[n]))
            check(m**4 * (left - right) >= extra, m, sign)
            products += 1
    print(f"Nonsquarefree indices: {identities} identities, {injections} distinct "
          f"images within slices, {products} product bounds")


def kernel_test():
    # Invert each column of the restricted convolution by direct recursion.
    limit = 72
    div = divisor_table(limit**2)
    primes = [p for p in range(2, limit**2 + 1) if len(div[p]) == 2]
    sf = [n for n in range(1, limit + 1)
          if all(n % (p*p) for p in primes if p*p <= n)]
    basis = overlap = multiple = 0
    for pattern in range(3):
        # Values at higher powers need not vanish at a forbidden prime.
        nu = [1] * (limit**2 + 1)
        for p in primes:
            t, j = p, 1
            while t <= limit**2:
                if pattern == 0:
                    coeff = j + 1
                elif pattern == 1:
                    coeff = 0 if j == 1 and p % 3 == 2 else (-1)**j * (j + p)
                else:
                    coeff = 0 if j >= 2 and p % 3 == 0 else p - j
                for u in range(t, limit**2 + 1, t):
                    if u % (p*t):
                        nu[u] *= coeff
                t *= p
                j += 1
        domain = [n for n in sf if nu[n]]
        for a in range(1, limit + 1):
            # Each rows[n] is the coefficient vector of c(n) in the g(v).
            rows, appears = {}, {}
            for n in domain:
                overlap += (gcd(a, n) > 1)
                row = {v: Fraction(nu[a*n // v], nu[n]) for v in div[a*n]}
                for t in div[n][:-1]:
                    for v, q in rows[t].items():
                        row[v] -= q
                rows[n] = {v: q for v, q in row.items() if q}
                for v in rows[n]:
                    appears.setdefault(v, []).append(n)
            if pattern == 0 and a == 2:
                check(appears[3] == [3, 6])
                check(rows[3][3] == 1 and rows[6][3] == Fraction(-1, 4))
            for v, positions in appears.items():
                b0, h = v // gcd(v, a), a // gcd(v, a)
                check(all(b % b0 == 0 and h % (b // b0) == 0
                          for b in positions), pattern, v, a)
                check(sum(Fraction(1, b) for b in positions) <= Fraction(a, v),
                      pattern, v, a)
                basis += 1
                multiple += (len(positions) > 1)
    check(multiple and overlap)
    print(f"Kernel columns with nonzero entries: {basis}, "
          f"including {multiple} with several entries")
    print(f"Kernel rows sharing a prime with the first index: {overlap}")


def feasible(rows):
    """Is there an x with x[0]=1 annihilated by all the given rows?"""
    # The left entry is a constant. Eliminate the other columns over Q
    # using integer cross multiplication.
    pivots = {}
    for row in rows:
        for i in range(len(row) - 1, 0, -1):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            a = pivots[i]
            row = [a[i]*r - row[i]*s for r, s in zip(row, a)]
        else:
            if row[0]:
                return False
    return True


def minima(coeff, primes, unique_mask=None):
    h = len(coeff) - 1
    eqs = [[int(i == j) for j in range(h+1)] for i in range(1, h+1)]
    eqs += [[coeff[i-j] if j <= i else 0 for j in range(h+1)]
            for i in range(1, h+1)]
    # A set bit imposes a zero. Extraneous zeros can only lower the cost.
    costs = {p: [p**h + sum(p**(h-1-i) for i in range(h) if not m & (1 << i))
                 for m in range(1 << h)] for p in primes}
    best = {p: costs[p][0]**2 for p in primes}
    winners = {p: set() for p in primes}
    for m in range(1 << (2*h)):
        if feasible([row for i, row in enumerate(eqs) if (m >> i) & 1]):
            for p, values in costs.items():
                cost = values[m >> h] * values[m % (1 << h)]
                if cost < best[p]:
                    best[p] = cost
                    winners[p].clear()
                if cost == best[p]:
                    winners[p].add(m)
    if unique_mask is not None:
        for p in primes:
            check(winners[p] == {unique_mask}, p, coeff, winners[p])
    return {p: Fraction(b, p**(2*h)) for p, b in best.items()}


def local_test():
    primes = (2, 3, 5, 11)
    tests = systems = unique = 0
    for h in range(1, 7):
        for k in range(1, 8):
            kernels = [[comb(k+j-1, j) for j in range(h+1)],
                       [(-1)**j * comb(k, j) for j in range(h+1)]]
            for inverse, coeff in enumerate(kernels):
                mask = None
                if h > k:
                    # The two ways of making one series constant tie at h=k.
                    all_zero = (1 << h) - 1
                    after_k = all_zero ^ ((1 << k) - 1)
                    x, y = (all_zero, after_k) if inverse else (after_k, all_zero)
                    mask = x | (y << h)
                    unique += len(primes)
                observed = minima(coeff, primes, mask)
                systems += 4**h
                for p, value in observed.items():
                    check(value == sum(Fraction(1, p**j) for j in range(min(h, k)+1)),
                          p, k, h, coeff, value)
                    tests += 1
    print(f"Divisor kernels and inverses: {systems} linear systems, {tests} local minima")
    print(f"Unique minimizing support pairs for truncations longer than k: {unique}")


def full_support_test():
    tests = 0
    for h in range(3, 7):
        v = [(-1)**(j//2) for j in range(h+1)]
        inv = [1, -1] + [2*(-1)**j for j in range(2, h+1)]
        for j in range(1, h+1):
            check(sum(v[i]*inv[j-i] for i in range(j+1)) == 0, j)
            check(v[j] + (v[j-2] if j >= 2 else 0) == int(j == 1), j)
        for series in (v, inv):
            for p, cost in minima(series, (2, 3, 5, 11)).items():
                check(cost == sum(Fraction(1, p**j) for j in range(4)), h, p)
                tests += 1
    print(f"Nowhere-zero example and inverse: {tests} local minima")


if __name__ == "__main__":
    boolean_test(4, 2)
    boolean_test(3, 3)
    boolean_test(3, 4)
    complements()
    grouping_and_sharpness()
    boundary_decimal()
    nonsquarefree_test()
    kernel_test()
    local_test()
    full_support_test()
