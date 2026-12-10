"""Exact rational rank certificates for h=4, t=5 seed b=a_i=1.

The harmless common weight normalization is omitted. In z=2x the weight is
z^t(z^2-4)^t/(z^2-1)^q. Column j multiplies by z^(2j).
Rows are the rational part and beta(h+2),...,beta(h+q) coefficients.
All coefficients are rational; modular nonsingularity certifies exact rank.
"""
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path


def mul(a,b,n):
    out=[Q(0)]*min(n,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:n-i]):
            if i+j<len(out): out[i+j]+=x*y
    return out


def seed(q,h):
    t=h+1; d=(q+t+1)//2
    columns=[]
    for j in range(d):
        p=[Q(comb(t+2*j,k)) for k in range(min(t+2*j+1,q))]
        p=mul(p,[Q(comb(t,k)*(-1)**(t-k)) for k in range(t+1)],q)
        p=mul(p,[Q(comb(t,k)*3**(t-k)) for k in range(t+1)],q)
        p=mul(p,[Q((-1)**k*comb(q+k-1,k),2**(q+k)) for k in range(q)],q)
        theta={l:p[q-l] for l in range(1,q+1)}
        # r comes from the finite tails at poles +/-1, using the zero at x=1.
        rat=2**h*sum((-1)**l*comb(l+h-1,h)*theta[l] for l in range(1,q+1))
        # Independently reconstruct the finite tails at both poles. The
        # derivative at x=1 is zero because the numerator has order h+1.
        zero=sum(comb(l+h-1,h)*theta[l]*(1+Q((-1)**(l+1),3**(l+h)))
                 for l in range(1,q+1))
        assert zero==0
        tail=2**h*sum(comb(l+h-1,h)*theta[l]*
                      (1+(-1)**l-Q((-1)**l,3**(l+h)))
                      for l in range(1,q+1))
        assert tail==rat
        betas=[-2**(h+1)*comb(l+h-1,h)*theta[l] for l in range(2,q+1,2)]
        columns.append([rat]+betas)
    return [[columns[j][i] for j in range(d)] for i in range(q//2+1)]


def mod_rank_pivots(mat,p):
    A=[[int(x.numerator%p)*pow(int(x.denominator%p),-1,p)%p for x in row] for row in mat]
    rank=0;piv=[];det=1
    for c in range(len(A[0])):
        hit=next((r for r in range(rank,len(A)) if A[r][c]),None)
        if hit is None: continue
        if hit!=rank: A[rank],A[hit]=A[hit],A[rank];det=-det
        v=A[rank][c];det=det*v%p
        A[rank]=[x*pow(v,-1,p)%p for x in A[rank]]
        for r in range(rank+1,len(A)):
            k=A[r][c]
            A[r]=[(x-k*y)%p for x,y in zip(A[r],A[rank])]
        piv.append(c);rank+=1
        if rank==len(A):break
    return rank,piv,det%p


if __name__=='__main__':
    out=[]
    for h,q in [(2,20),(4,26),(4,28),(4,30),(4,32),(4,34),(4,36),(4,40)]:
        mat=seed(q,h)
        checks=[]
        for p in (1000000007,1000000009):
            rank,cols,det=mod_rank_pivots(mat,p)
            assert rank==q//2+1
            checks.append({'prime':p,'rank':rank,'columns':cols,'minor_mod_p':det})
        rec={'h':h,'q':q,'endpoint':h+q,'rows':len(mat),'columns':len(mat[0]),
             'rank_checks':checks,'matrix':[[str(x) for x in row] for row in mat]}
        out.append(rec)
        print(json.dumps({k:v for k,v in rec.items() if k!='matrix'}),flush=True)
    Path('seed-certificates.json').write_text(json.dumps(out,indent=2)+'\n')
