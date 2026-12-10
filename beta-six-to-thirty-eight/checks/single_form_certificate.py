#!/usr/bin/env python3
"""Rigorous constants and a dilation seed for a fourth-derivative beta form.

The arithmetic integral uses the isolated-pole envelope. All decisions and
all upper bounds in the certificate use integer or rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, isqrt, prod
import argparse
import json
import sys

N, K, S, T, D = 156, 109, 51, 5, 4
PREF = S % 2
L = N + 2 * K
R = Q(K, N)
G = sum((1 - Q(2*j, N) for j in range(S)), Q(0)) - T * Q(L, N)
SCALE = 2**60


def event_points(cutoff):
    # Each boundary is y = (s*x + t)/N modulo one.
    lines = {(j, 0) for j in range(S)} | {(N-j, 0) for j in range(S)}
    lines.update([(-K, -N//2), (N+K, -N//2)])
    differences = {(s2-s1, t1-t2) for (s1, t1), (s2, t2) in
                   combinations(sorted(lines), 2) if s2>s1}
    points = {Q(j) for j in range(1, cutoff+1)}
    for s, t in differences:
        low = (s-t)//N + 1
        high = (cutoff*s-t-1)//N
        points.update(Q(t+j*N, s) for j in range(low, high+1))
    return sorted(points)


def envelope_numerator(a, b):
    # At x=a/b integrate over the allowed y interval using a jump sweep.
    den = N*b
    cap = min(den, N*(a-b))
    jumps = {}
    def add(pos, val):
        pos %= den
        if 0 < pos < cap:
            jumps[pos] = jumps.get(pos,0) + val
    base = 0
    for j in range(S):
        lo, hi = j*a, (N-j)*a
        base += (-lo)//den - (-hi)//den
        add(lo, 1)
        add(hi, -1)
    half = N//2*b
    base -= T*((K*a+half)//den - (-(N+K)*a+half)//den)
    add(-K*a-half, -T)
    add((N+K)*a-half, T)
    maximum = base
    for pos in sorted(jumps):
        base += jumps[pos]
        maximum = max(maximum, base)
    return max(0, D+maximum)*G.denominator - G.numerator*(a//b)


def arithmetic(cutoff):
    points = event_points(cutoff)
    upper = 0
    for left, right in zip(points, points[1:]):
        a,b = left.as_integer_ratio()
        c,d = right.as_integer_ratio()
        # The mediant lies strictly inside the cell.
        height = envelope_numerator(a+c,b+d)
        numerator = SCALE*height*(b*c-a*d)
        denominator = G.denominator*a*c
        upper += -((-numerator)//denominator)
    # Uniformly e(x) <= S+D+T+G*{x}. The simpler constant suffices.
    tail = Q(S+D+T+G, cutoff)
    total = Q(upper, SCALE)+tail
    return {"cells":len(points)-1, "cutoff":cutoff, "body_upper":str(Q(upper,SCALE)),
            "tail_upper":str(tail), "odd_upper":str(total), "decimal":float(total)}


def mul_linear(poly, constant):
    result = [0]*(len(poly)+1)
    for i, coeff in enumerate(poly):
        result[i] += constant*coeff
        result[i+1] += coeff
    return result


def phase_polynomial():
    pos, neg = [1], [1]
    for c in [L]*T + [K+j for j in range(S)]:
        pos = mul_linear(pos, c)
    for c in [0]*T + [K+N-j for j in range(S)]:
        neg = mul_linear(neg, c)
    P = [u-v for u,v in zip(pos,neg)]
    while P[-1]==0:
        P.pop()
    signs = [1 if c>0 else -1 for c in P if c]
    assert signs[0]==1 and signs[-1]==-1
    assert sum(a!=b for a,b in zip(signs,signs[1:]))==1
    return P


def log_interval(x):
    assert x>0
    def unit(y):
        w=(y-1)/(y+1)
        terms=33
        lo=2*sum((w**(2*j+1)/(2*j+1) for j in range(terms)),Q(0))
        hi=lo+2*w**(2*terms+1)/((2*terms+1)*(1-w*w))
        return Q(floor(lo*SCALE),SCALE),Q(ceil(hi*SCALE),SCALE)
    k=0
    while x<1:
        x*=2
        k-=1
    while x>2:
        x/=2
        k+=1
    lo,hi=unit(x)
    l2,h2=unit(Q(2))
    return lo+min(k*l2,k*h2),hi+max(k*l2,k*h2)


def analytic():
    P=phase_polynomial()
    def sign_at(y):
        val=0
        for c in reversed(P):
            val=val*y+c
        return val>0
    yl,yr=Q(0),Q(1)
    while sign_at(yr):
        yr*=2
    for _ in range(42):
        mid=(yl+yr)/2
        if sign_at(mid):
            yl=mid
        else:
            yr=mid
    xl,xr=R+yl/N,R+yr/N
    def xlog(offset):
        a,b=xl+offset,xr+offset
        lo=log_interval(a)[0]
        hi=log_interval(b)[1]
        corners=[a*lo,b*lo,a*hi,b*hi]
        return min(corners),max(corners)
    phase=T*(xlog(1+R)[1]-xlog(-R)[0])
    for j in range(S):
        phase+=xlog(Q(j,N))[1]-xlog(1-Q(j,N))[0]
    two_cost=2*T*Q(L,N)*log_interval(Q(2))[1]
    return {"saddle_interval":[str(xl),str(xr)],"descartes_sign_changes":1,
            "phase_upper":str(phase),"two_adic_upper":str(two_cost),
            "phase_decimal":float(phase),"two_adic_decimal":float(two_cost)}


def seed(p):
    assert p>2*N+L and all(p%q for q in range(2,isqrt(p)+1))
    addr=[N-2*a for a in range(N+1)]
    orders=[sum(j<=a<=N-j for j in range(S)) for a in range(N+1)]
    roots=range(-L+1,L,2)
    beta=[0]*(S+D+1)
    harm=[0]*len(beta)
    rho=0
    checks=[0]*3
    points=[N+L+2,N+L+4,N+L+6]
    for a,(x,B) in enumerate(zip(addr,orders)):
        factors=[(x-r,T) for r in roots]
        factors.extend((x-y,-b) for y,b in zip(addr,orders) if y!=x)
        order=PREF if x==0 else 0
        if x and PREF:
            factors.append((x,PREF))
        # The Taylor coefficients of the regular part satisfy k*c_k =
        # sum_{i=1}^k s_i*c_{k-i}, from its logarithmic derivative.
        c0=1
        power_sums=[0]*B
        for v,e in factors:
            c0=c0*pow(v,e,p)%p
            inv=pow(v,-1,p)
            power=e
            for k in range(1,B-order):
                power=power*inv%p
                power_sums[k]+=power if k%2 else -power
        coeff=[c0]
        for k in range(1,B-order):
            coeff.append(sum(power_sums[i]*coeff[k-i] for i in range(1,k+1))*pow(k,-1,p)%p)
        coeff=[0]*order+coeff
        for i in range(1,B+1):
            c=coeff[B-i]
            w=(-1)**a*prod(range(i,i+D))*c
            s=i+D
            beta[s]=(beta[s]+w)%p
            rho=(rho-w*harm[s])%p
            for idx,y in enumerate(points):
                checks[idx]=(checks[idx]+c*pow(y-x,-i,p))%p
        for s in range(D+1,len(beta)):
            harm[s]=(harm[s]+(-1)**a*pow(2*a+1,-s,p))%p
    for idx,y in enumerate(points):
        direct=pow(y,PREF,p)
        for r in roots:
            direct=direct*pow(y-r,T,p)%p
        for x,b in zip(addr,orders):
            direct=direct*pow(y-x,-b,p)%p
        assert direct==checks[idx]
    assert rho and not any(beta[1::2])
    return {"prime":p,"seed":rho,"partial_fraction_checks":checks}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--cutoff',type=int,default=1600)
    parser.add_argument('--part',choices=['arithmetic','analytic','seed','all'],default='all')
    args=parser.parse_args()
    result={"N":N,"K":K,"S":S,"T":T,"derivative":D,"G":str(G)}
    if args.part in ('analytic','all'):
        result['analytic']=analytic()
    if args.part in ('seed','all'):
        result['seeds']=[seed(p) for p in (10007,10009)]
    if args.part in ('arithmetic','all'):
        result['arithmetic']=arithmetic(args.cutoff)
    if args.part=='all':
        total=sum(Q(result[a][b]) for a,b in [('analytic','phase_upper'),('analytic','two_adic_upper'),('arithmetic','odd_upper')])
        result['cleared_upper']=str(total)
        result['cleared_decimal']=float(total)
        assert total<0
    print(json.dumps(result,indent=2))
