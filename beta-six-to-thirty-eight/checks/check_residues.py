"""Compare certified box parameters to counts of actual poles and zeros at primes."""

import gzip
import json
from bisect import bisect_left, bisect_right
from collections import Counter
from math import isqrt

from check_seed_and_bounds import BASE


def ceil_div(a,b):
    return -((-a)//b)


def number_in_progression(first,step,lo,hi):
    return (hi-first)//step - ceil_div(lo-first,step) + 1


def next_prime(n):
    p = max(3,n)|1
    while any(p%i == 0 for i in range(3,isqrt(p)+1,2)):
        p += 2
    return p


def box_parameters(atoms,G,l,h,lo,hi):
    # For p/M=u/G, 2r/M=v/G the relevant endpoints are linear-fractional
    # in u,v. Taking extrema over all four rectangle corners avoids branching
    # on the sign of the numerator. Return integral lower/upper counts.
    from fractions import Fraction as Q
    corners = [(u,v) for u in (l,h) for v in (lo,hi)]
    zero = (1 + min((2*G+v)//(2*u) for u,v in corners)
            + min((2*G-v)//(2*u) for u,v in corners))
    poles = {}
    for a in atoms:
        right = max(Q(2*a-v-u,2*u) for u,v in corners)
        left = max(Q(2*a+v+u,2*u) for u,v in corners)
        poles[a] = ceil_div(right.numerator,right.denominator) + ceil_div(left.numerator,left.denominator)-1
    return zero,poles


def main():
    cert = json.loads(gzip.decompress((BASE/"profile38-arith-r4.json.gz").read_bytes()))
    G = cert["G"]
    cells = cert["cells"]
    ends = [c[1] for c in cells]
    mult = Counter(a*G//1000 for a in cert["profile"]["profile"])
    samples = {1000:[103,419,839,997,1109,1999,2100,4700,9380],
               1000000:[3163,4999,10000,25001,50003,100003]}
    used = checked = 0
    for M,targets in samples.items():
        for target in targets:
            p = next_prime(target)
            if p*p<=10*M or (2*M+1)%p==0:
                continue
            used += 1
            l,h,*_ = cells[bisect_left(ends,ceil_div(G*p,M))]
            assert l*M<G*p<=h*M
            # A uniform cut is enough; bound validity does not rely on optimal cuts.
            # Also use all corner breakpoints of the original grid in this cell.
            cuts = {0,h}
            for a in (*mult,G):
                for u in (l,h):
                    for t in (2*a,-2*a,u+2*a,u-2*a):
                        k = t%(2*u)
                        if 0 < min(k,2*u-k) < h:
                            cuts.add(min(k,2*u-k))
            cuts = sorted(cuts)
            table = [box_parameters(mult,G,l,h,a,b) for a,b in zip(cuts,cuts[1:])]
            atoms = {a:a*M//G for a in mult}
            norm_low = sum(v*(2*a//h) for a,v in mult.items())-5*(2*G//l)
            norm_exact = sum(mult[a]*(2*k//p) for a,k in atoms.items())-5*((2*M+1)//p)
            assert norm_low<=norm_exact
            residues = {1,p//4,p//2}
            for cut in cuts:
                near = cut*M//(2*G)
                residues.update(i for i in (near-1,near,near+1) if 0<i<=p//2)
            for r in sorted(residues):
                index = min(len(table)-1,bisect_right(cuts,(2*r*G)//M)-1)
                zero_lower,pole_upper = table[index]
                assert zero_lower<=number_in_progression(r,p,-M,M)
                # 2x=2r+(2j+1)p is odd, and |2x|<2a. Count directly on
                # the odd-integer lattice, so strict endpoints are explicit.
                for a,k in atoms.items():
                    count = number_in_progression(2*r+p,2*p,-2*k+1,2*k-1)
                    assert 0<=count<=pole_upper[a]
                    checked += 1
    print(f"{used} primes, {checked} block/residue comparisons, all valid.")


if __name__=="__main__":
    main()
