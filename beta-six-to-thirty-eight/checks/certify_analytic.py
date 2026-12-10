"""Arb interval certificate for a proposed beta determinant root measure.

The finite contour is covered by rational intervals. Every interval is
retained until its rigorous upper bound is small enough; no sampled value
is used as an upper bound. A separate decreasing bound covers the tail.
"""
import argparse,heapq,json,time
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from flint import arb,acb,ctx

ctx.prec=120
SCALE=2**70


def ball(q):
    q=Q(q)
    return arb(q.numerator)/q.denominator


def upper(q):
    n=(q.upper()*SCALE).ceil().unique_fmpz()
    assert n is not None
    return Q(int(n),SCALE)


def ylogy(lo,hi):
    a=ball(lo)*ball(lo).log() if lo else arb(0)
    b=ball(hi)*ball(hi).log() if hi else arb(0)
    ans=a.union(b)
    # Include the only turning point 1/e unless interval comparisons prove
    # it lies outside this cell. This enclosure shrinks with the cell.
    critical=1/arb(1).exp()
    if not ball(hi)<critical and not ball(lo)>critical:
        ans=ans.union(-critical)
    return ans


class Envelope:
    def __init__(self,p,e,Y=Q(8)):
        self.C=Q(p['C']);self.t=p['h']+1;self.eta=Q(p['eta']);self.Y=Y
        self.alpha=[Q(a,1000) for a in p['profile']]
        self.fam=Counter(self.alpha)
        self.omega=sum(self.alpha)-self.t
        assert 2*self.C<self.omega and max(self.alpha)<1
        self.centers=[(Q(x),Q(y)) for x,y in e['centers']]
        self.cc=[acb(ball(x),ball(y)) for x,y in self.centers]
        self.delta=ball(Q(1,50))
        self.S=sum((m*2*ball(a)*((2*ball(a)).log()-1)
                    for a,m in self.fam.items()),arb(0))-2*self.t*(arb(2).log()-1)
        z=acb(ball(self.eta),1)
        self.zero_constant=(z*z.log()).real
        self.cache={};self.calls=0
        self.R=max([Q(1)]+[abs(x)+abs(y)+Q(1,50) for x,y in self.centers])

    def parts(self,lo,hi):
        key=(lo,hi)
        if key in self.cache:return self.cache[key]
        y=ball(lo).union(ball(hi)) if lo!=hi else ball(lo)
        z=acb(1+ball(self.eta)*y,y);Z=z*z
        F=lambda w:(w*w.log()).real
        I1=F(z+1)-ball(self.eta)*ylogy(lo,hi)-y*self.zero_constant-2
        G=self.S+self.t*I1
        for a,m in self.fam.items():
            G-=m*(F(z+ball(a))-F(z-ball(a))-2*ball(a))
        base=G-arb.pi()*y
        K=[abs(Z-c).max(self.delta).log()+abs(Z-c.conjugate()).max(self.delta).log()
           for c in self.cc]
        self.calls+=1
        self.cache[key]=(base,K)
        return base,K

    def value(self,s,w,lo,hi):
        b,K=self.parts(lo,hi)
        return b+sum((ball(s)*ball(a)*k for a,k in zip(w,K) if a),arb(0))

    def tail(self,s):
        # r=|1+(eta+i)y| increases. All positive error terms below decrease.
        r=abs(acb(1+ball(self.eta)*ball(self.Y),ball(self.Y)))
        a=ball(max(self.alpha))
        return (self.S-ball(2*self.omega-4*s)*r.log()+2*self.t/r+
                2*ball(sum(self.alpha))*a/(r-a)+2*ball(s*self.R)/(r*r)
                -arb.pi()*ball(self.Y))

    def certify(self,s,w,tol=Q(1,1000)):
        assert sum(w)==1 and min(w)>=0
        heap=[];counter=0;best=-float('inf')
        def add(lo,hi):
            nonlocal counter,best
            v=self.value(s,w,lo,hi)
            assert v.is_finite()
            u=upper(v)
            mid=(lo+hi)/2
            best=max(best,float(self.value(s,w,mid,mid).lower()))
            counter+=1
            heapq.heappush(heap,(-float(u),counter,lo,hi,u))
        for i in range(16):add(self.Y*i/16,self.Y*(i+1)/16)
        splits=0
        while -heap[0][0]>best+float(tol):
            _,_,lo,hi,_=heapq.heappop(heap)
            mid=(lo+hi)/2
            add(lo,mid);add(mid,hi);splits+=1
            if splits>300000:raise RuntimeError('interval budget exceeded')
        # Every retained interval still covers its part of [0,Y]. Use the
        # exact maximum of their outward bounds, independent of heap rounding.
        finite=max(row[4] for row in heap)
        tail=upper(self.tail(s))
        vmax=max(finite,tail)
        return {'s':str(s),'upper':str(vmax),'finite_upper':str(finite),
                'tail_upper':str(tail),'upper_decimal':float(vmax),
                'intervals':len(heap),'splits':splits}


def run(profile,proposal,tol):
    p=json.loads(Path(profile).read_text());e=json.loads(Path(proposal).read_text())
    env=Envelope(p,e);N=len(e['weights_1e8']);assert N>0
    weights=[[Q(v,10**8) for v in row] for row in e['weights_1e8']]
    assert all(sum(row)==1 and min(row)>=0 for row in weights)
    weights=[weights[0]]+weights
    records=[];start=time.time()
    for i,row in enumerate(weights):
        rec=env.certify(env.C*i/N,row,tol)
        records.append(rec)
        print(json.dumps(rec),'elapsed',round(time.time()-start,2),flush=True)
    v=[Q(row['upper']) for row in records]
    integral=env.C/N*(sum(v)-v[0]/2-v[-1]/2)
    correction=-2*ball(env.C)**2*(2*ball(env.C)).log()+3*ball(env.C)**2
    analytic=integral+upper(correction)
    result={'profile':p,'proposal':proposal,'precision_bits':ctx.prec,'tolerance':str(tol),
            'knots':records,'integral_upper':str(integral),
            'factorial_correction_upper':str(upper(correction)),
            'analytic_upper':str(analytic),'analytic_decimal':float(analytic),
            'interval_evaluations':env.calls,'seconds':time.time()-start}
    out=Path(profile).with_name(Path(profile).stem+'-analytic-certified.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print('CERTIFIED ANALYTIC UPPER',float(analytic),'seconds',result['seconds'])


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('profile');a.add_argument('proposal')
    a.add_argument('--tolerance',default='1/1000');p=a.parse_args()
    run(p.profile,p.proposal,Q(p.tolerance))
