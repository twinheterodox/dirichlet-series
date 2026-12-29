"""Exact examples for Matching divisor counts before and after sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod


def corners():
    e = (2, 3, 1, 2, 1, 1, 1, 1)
    s = 2
    reserved = {0, 3, 4}
    desc = []
    for r in range(s+1):
        for ids in combinations(range(len(e)), r):
            for levels in product(*(range(e[i]) for i in ids)):
                desc.append(dict(zip(ids, levels)))
    matrix = []
    ncheck = 0
    for j in desc:
        free = [i for i in range(len(e)) if i not in j and i not in reserved]
        orientations = [0, 0]
        totals = [[0]*len(desc) for _ in orientations]
        for v in product((0, 1), repeat=len(free)):
            base = [1]*len(e)
            for i, z in zip(free, v):
                base[i] = z
            for i in j:
                base[i] = j[i]
            sign = 1 if sum(base) % 2 else -1
            orientation = int(sign == 1)
            orientations[orientation] += 1
            for extra in product((0, 1), repeat=len(j)):
                point = base.copy()
                for i, z in zip(j, extra):
                    point[i] += z
                assert any(point[i] for i in reserved)
                change = 1 if sum(point) % 2 else -1
                for k, target in enumerate(desc):
                    if all(point[i] <= level for i, level in target.items()):
                        totals[orientation][k] += change * sign
                    ncheck += 1
        col = []
        for k, target in enumerate(desc):
            value = Q(0)
            if j.items() <= target.items():
                value = prod((1 if level else 0 if i in reserved else Q(1, 2))
                             for i, level in target.items() if i not in j)
            for r in range(2):
                assert Q(totals[r][k], orientations[r]) == value
            col.append(value)
        matrix.append(col)
    for a, j in enumerate(desc):
        for b, k in enumerate(desc):
            assert sum(matrix[a][l] * matrix[l][b] * (-1)**(len(k)-len(h))
                       for l, h in enumerate(desc) if matrix[a][l] and matrix[l][b]) == (a == b)
    print("Corner and target comparisons:", ncheck)
    print("Average matrix entries checked in both orientations:", len(desc)**2)
    print("Inverse product entries:", len(desc)**2)


def coverage():
    # All possible residue classes and all relevant offsets for a small model.
    count = 0
    length, u, maximum = 3, 16, 256
    for residue in range(u):
        for off in range(-maximum-length, length+1):
            valid = [z for z in range(residue, maximum+1, u) if abs(z+off) > length]
            assert valid[0] <= 2*u and maximum-valid[-1] <= 2*u
            assert all(b-a <= 2*u for a, b in zip(valid, valid[1:]))
            # A later interval of width 2u suffices, regardless of its origin.
            # Translate it to [0,2u] and merge the closed translates in order.
            right = valid[0] + 2*u
            for d in valid[1:]:
                assert d <= right
                right = d + 2*u
            assert valid[0] <= 2*u and right >= maximum
            count += 1
    print("Coverage tests for a finite digit interval:", count)
    count = 0
    for digit in product((0, 1), repeat=6):
        for weak in product((0, 1), repeat=7):
            result = [0]*7
            for i, z in enumerate(digit):
                move = int(weak[i] and not weak[i+1])
                result[i+move] += z << move
            assert max(result) <= 3
            assert all(not result[i] or not weak[i] or weak[i+1] for i in range(6))
            assert sum(z << (6-i) for i, z in enumerate(digit)) == sum(
                z << (6-i) for i, z in enumerate(result))
            count += 1
    print("Transfers of six binary digits:", count)


def windows():
    # Scheduled ends occur at positive multiples of L. A window (x,x+J]
    # excludes its left endpoint and includes its right endpoint.
    periods = stretches = 0
    for length in range(2, 17):
        for width in range(1, 2*length+1):
            prefix = [0]
            for x in range(3*length):
                avoids = all(n % length for n in range(x+1, x+width+1))
                prefix.append(prefix[-1] + int(avoids))
            expected = max(0, length-width)
            for offset in range(length):
                assert prefix[offset+length] - prefix[offset] == expected
                periods += 1
                for size in range(2*length):
                    actual = prefix[offset+size] - prefix[offset]
                    assert abs(actual*length - size*expected) <= length**2
                    stretches += 1
    print("Whole periods of window starts:", periods)
    print("Arbitrary offsets and partial periods:", stretches)


def divisors(n):
    return {a for d in range(1, isqrt(n)+1) if n % d == 0 for a in (d, n//d)}


def direct():
    rows = [divisors(n) for n in (30, 15, 10, 6)]
    ds = sorted(rows[0])
    counts = [0]*5
    for bits in product((0, 1), repeat=len(ds)):
        marked = {d for bit, d in zip(bits, ds) if bit}
        ok = [len(row & marked) == v for row, v in zip(rows, (6, 4, 4, 4))]
        for omitted in range(5):  # index 4 means no omission
            counts[omitted] += all(hit for i, hit in enumerate(ok) if i != omitted)
    assert counts == [2, 1, 1, 1, 0]
    print("Assignments omitting 30, 15, 10, 6 or nothing:", *counts)

    cases = universal = 0
    for x in range(1, 16):
        for w in range(1, 6):
            rows = [divisors(n) for n in range(x+1, x+w+1)]
            freq = Counter(d for row in rows for d in row)
            shared = {d for d, f in freq.items() if f > 1}
            prediction = all(len(row & shared) <= (len(row)+1)//2 for row in rows)
            # All reachable vectors, allowing each possible mark once.
            seen = {(0,)*w}
            for d in freq:
                seen |= {tuple(c+(d in row) for c, row in zip(v, rows)) for v in seen}
            targets = product(*(range((len(r)+1)//2, len(r)+1) for r in rows))
            assert prediction == all(v in seen for v in targets)
            assert prediction or w > isqrt(x)+1
            cases += 1
            universal += prediction
    print("Windows checked, windows admitting all upper-half counts:", cases, universal)
    for a in range(1, 1001):
        n = a*(a+1)
        assert isqrt(n-1) == a
        ds = divisors(n)
        shared = {d for d in ds if d <= a+1}
        assert len(shared) > (len(ds)+1)//2
        assert all(n < n+d <= n+a+1 and (n+d) % d == 0 for d in shared)
    print("Sharpness examples for the class of tables:", a)
    cases = 0
    for x in range(1, 1001):
        bound = isqrt(x)
        rows = [divisors(n) for n in range(x+1, x+bound+2)]
        for pattern in range(3):
            targets = []
            chosen = set(range(1, bound+1))
            for j, row in enumerate(rows):
                v = [(len(row)+1)//2, len(row), len(row)-(j % (len(row)//2+1))][pattern]
                targets.append(v)
                available = sorted(d for d in row if d > bound)
                assert not chosen.intersection(available)
                needed = v-len(row & chosen)
                assert 0 <= needed <= len(available)
                chosen.update(available[:needed])
            assert [len(row & chosen) for row in rows] == targets
            cases += 1
    print("Explicit assignments for entire direct windows:", cases)


def block(u):
    # The integer u>1 belongs to exactly one dyad (Y,2Y].
    y = 1 << ((u-1).bit_length()-1)
    return y, (u-y-1)//isqrt(y)


def trials(x, j, z):
    return [(i, b, (x+i)//b) for i in range(1, j+1)
            for b in range(j+1, z+1) if (x+i) % b == 0]


def quotients():
    # Deterministic starts throughout the interval, including the two extremes.
    windows_checked = queries = 0
    for e in (32, 40, 48, 56):
        X, z = 2**e, 2**(e//8)
        for j in (1, 2, 4, 7):
            for h in range(502):
                x = X+h*(X-1)//501
                rows = trials(x, j, z)
                assert len(rows) == len({block(u) for i, b, u in rows})
                windows_checked += 1
                queries += len(rows)
    print("Separated blocks, windows and queries:", windows_checked, queries)

    # Compute all binary hit patterns, including their multiplicities, on
    # six prime questions sharing the same starting integer in each example.
    configs = 0
    for e, j, step in ((40, 1, 2*3*5*7*11*13), (48, 2, 3*5*7*11*13*17),
                       (56, 4, 5*7*11*13*17*19)):
        X = 2**e
        x = (X//step + 2)*step-1
        rows = trials(x, j, 2**(e//8))
        tested = [row for row in rows if len(divisors(row[1])) == 2][:6]
        keys = [block(u) for i, b, u in tested]
        assert len(tested) == len(set(keys)) == 6
        periods = {key: 3 + key[0].bit_length() % 3 for key in keys}
        observed = Counter()
        for values in product(*(range(periods[key]) for key in keys)):
            phases = dict(zip(keys, values))
            outcome = tuple(u % periods[block(u)] == phases[block(u)] for i, b, u in tested)
            observed[outcome] += 1
        assert len(observed) == 2**len(tested)
        for outcome, count in observed.items():
            assert count == prod(1 if hit else periods[k]-1 for k, hit in zip(keys, outcome))
        configs += sum(observed.values())
    print("Block-residue assignments in exact joint counts:", configs)

    cases = 0
    for length in range(2, 12):
        for r in range(length):
            for size in (1, length-1, length, length+1, 2*length, 4*length+1, 9*length-1):
                first = 105
                rows = range(first, first+size)
                scheduled = {u for u in rows if u % length == r}
                full = {u for u in scheduled if u-length+1 >= first}
                for bad in (set(), set(sorted(full)[:1]), set(sorted(full)[1::3])):
                    kept = full-bad
                    singles = set(rows)-{u-i for u in kept for i in range(length)}
                    principal = {u for u in kept if u+length in kept}
                    assert len(singles) <= 2*(length-1)+len(bad)*length
                    assert len(scheduled-principal) <= 2+2*len(bad)
                    assert principal <= scheduled
                    assert not (kept & {u+1 for u in singles})
                    for j in range(1, length+2):
                        total = max(0, size-j+1)
                        avoid = sum(not (set(range(x+1, x+j+1)) & scheduled)
                                    for x in range(first-1, first-1+total))
                        assert abs(avoid*length - total*max(0, length-j)) <= length**2
                    cases += 1
    print("Blocks with clipped runs and tested splitting rules:", cases)


def prime_vectors():
    # At X=2^48 each n_i in these windows has exactly two prime divisors
    # in the tested range J < p <= 64. The other prime divisors play no role.
    configs = vectors = 0
    for j, x in ((2, 281474976712004), (3, 281474977895824), (4, 281475663340584)):
        assert 2**48 < x+1 <= 2**49
        rows = [row for row in trials(x, j, 64) if len(divisors(row[1])) == 2]
        assert [i for i, p, u in rows] == [i for i in range(1, j+1) for _ in range(2)]
        keys = [block(u) for i, p, u in rows]
        assert len(set(keys)) == 2*j
        periods = {key: 2 + key[0].bit_length() % 3 for key in keys}
        counts = Counter()
        for residues in product(*(range(periods[key]) for key in keys)):
            phase = dict(zip(keys, residues))
            hits = [0]*j
            for i, p, u in rows:
                key = block(u)
                hits[i-1] += (u % periods[key] == phase[key])
            counts[tuple(hits)] += 1
            configs += 1

        # At a single row with periods a,b, one residue in each block hits.
        # The exact numbers of choices for 0, 1 and 2 hits follow immediately.
        marginal = []
        for i in range(j):
            a, b = [periods[k] for k in keys[2*i:2*i+2]]
            marginal.append(((a-1)*(b-1), a+b-2, 1))
        for v in product(range(3), repeat=j):
            assert counts[v] == prod(m[h] for m, h in zip(marginal, v))
            vectors += 1
    print("Consecutive prime-count vectors and residue assignments:", vectors, configs)


def nested_sets():
    # Test the deterministic implication for every colouring in two models.
    # All rows dividing n are checked against the SAME list of nested sets.
    total = eligible = tests = 0
    for n, b in ((12, 3), (30, 3)):
        ds = sorted(divisors(n))
        groups = [divisors(u) for u in ds]
        for colors in product(range(1, b+1), repeat=len(ds)):
            total += 1
            if max(Counter(colors).values()) > b:
                continue
            eligible += 1
            candidates = [{d for d, c in zip(ds, colors) if c <= j} for j in range(1, b+1)]
            for group in groups:
                counts = [len(group & candidate) for candidate in candidates]
                assert counts[-1] == len(group)
                assert counts[0] <= b and all(0 <= y-x <= b for x, y in zip(counts, counts[1:]))
                for v in range(len(group)+1):
                    assert min(abs(v-m) for m in counts) <= b
                    tests += 1
    print("Colourings, admissible colourings and target comparisons:", total, eligible, tests)


if __name__ == "__main__":
    direct()
    corners()
    coverage()
    windows()
    quotients()
    prime_vectors()
    nested_sets()
