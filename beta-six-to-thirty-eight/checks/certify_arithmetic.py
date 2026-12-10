"""Exact integer odd-prime cell bounds for shifted beta determinants.

Adapted for the fourth derivative from Shawn Krisman, Beta22/Arith/cert/cellcert.py.
Copyright 2026 Shawn Krisman. See NOTICE-upstream.txt and the repository LICENSE.
Prices are untrusted floating proposals; every accepted bound is integer.
The theorem supplying these bounds is generalized in the accompanying note.
"""
import argparse,gzip,json,time
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path


def qmax(d,lo,hi):
    m=min(hi,max(lo,d//2));n=min(hi,m+1)
    return max(d*m-m*m,d*n-n*n)


def hbox(T,nu,lam,cap,good,t):
    if cap<=0:return 0
    if not good:return max(0,qmax(T-lam+t,0,cap))
    s=nu-lam
    flat=max(0,(T-nu)*min(s,cap)) if s>=0 else 0
    return max(flat,qmax(T-lam,max(s,0),cap) if max(s,0)<=cap else 0)


class Checker:
    def __init__(self,profile,C,t,G):
        assert G%1000==0 and (2*C*G).denominator==1
        self.fam=sorted(Counter(profile).items(),reverse=True)
        self.ats=[(a*G//1000,m) for a,m in self.fam]
        self.t=t;self.G=G;self.Bp=int(2*C*G)

    def cuts(self,l,h):
        cs={0,h}
        for a in [a for a,m in self.ats]+[self.G]:
            for u in (l,h):
                for y in ((2*a)%(2*u),(u+2*a)%(2*u),
                          (u-2*a)%(2*u),(-2*a)%(2*u)):
                    yy=y if y<=u else 2*u-y
                    if 0<yy<h:cs.add(yy)
        return sorted(cs)

    def data(self,l,h):
        G=self.G;t=self.t
        nu=sum(m*(2*a//h) for a,m in self.ats)-t*(2*G//l)
        cuts=self.cuts(l,h);data=[]
        for yl,yh in zip(cuts,cuts[1:]):
            zlo=(2*G+yl)//(2*h)
            zlo+=(2*G-yh)//(2*h if 2*G>=yh else 2*l)
            zlo+=1
            ph=[]
            for a,m in self.ats:
                n1=2*a-yl;u=l if n1>=0 else h
                p1=(n1-u-1)//(2*u)
                p2=(2*a+yh+l-1)//(2*l)
                ph.append(p1+p2+1)
            cap=sum(m*p for (a,m),p in zip(self.ats,ph))
            assert cap>=0
            data.append((yh-yl,nu+t*zlo-cap,cap,ph[0]<=1))
        return nu,data

    def value(self,l,h,T,cache=None):
        nu,data=self.data(l,h) if cache is None else cache
        total=sum(width*hbox(T,nu,lam,cap,good,self.t)
                  for width,lam,cap,good in data)
        j0=self.Bp//l
        return T*self.Bp-total-2*self.Bp*j0+l*j0*(j0+1)

    def choose(self,l,h):
        cache=self.data(l,h)
        nu,data=cache
        lo=min([nu]+[lam-self.t for width,lam,cap,good in data])-2
        hi=max([nu]+[lam+2*cap for width,lam,cap,good in data])+self.t+2
        # Discrete concavity of this dual lower bound. Final validity does
        # not require a maximizing price, only a specified integer price.
        while hi-lo>3:
            mid=(lo+hi)//2
            if self.value(l,h,mid+1,cache)>=self.value(l,h,mid,cache):lo=mid
            else:hi=mid+1
        T=max(range(lo,hi+1),key=lambda x:self.value(l,h,x,cache))
        return T,self.value(l,h,T,cache),len(cache[1])


def run(profile_path,refine=1,verify=None):
    dat=json.loads(Path(profile_path).read_text())
    C=Q(dat['C']);t=dat['h']+1;q=len(dat['profile']);G=10**6
    checker=Checker(dat['profile'],C,t,G)
    if verify:
        record=json.loads(gzip.decompress(Path(verify).read_bytes()))
        assert record['profile']==dat and record['G']==G
        pairs=record['cells']
    else:
        regions=[(2000,10000,10),(10000,50000,50),
                 (50000,300000,100),(300000,int(2*C*G),1000)]
        pairs=[]
        for lo,hi,w in regions:
            step=max(1,w//refine)
            pairs.extend((l,min(l+step,hi),None,None) for l in range(lo,hi,step))
    total=0;boxes=0;res=[];start=time.time();last=2000
    for i,(l,h,T,L) in enumerate(pairs):
        assert l==last and l<h;last=h
        if verify:
            value=checker.value(l,h,T)
            assert value==L
        else:
            T,L,nb=checker.choose(l,h);boxes+=nb
        total+=(h-l)*L
        res.append([l,h,T,L])
        if i and i%5000==0:print('cells',i,'seconds',round(time.time()-start,1),flush=True)
    assert last==int(2*C*G)
    main=Q(total,2*G*G)
    small=(q+dat['h'])*C/Q(500)
    out={'profile':dat,'G':G,'main':str(main),'small_prime_charge':str(small),
         'odd_lower_bound':str(main-small),'main_decimal':float(main),
         'odd_decimal':float(main-small),'number_cells':len(res),'boxes':boxes,
         'seconds':time.time()-start,'cells':res}
    path=Path(profile_path).with_name(Path(profile_path).stem+f'-arith-r{refine}.json.gz')
    if not verify:path.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode()))
    print(json.dumps({k:v for k,v in out.items() if k not in ('cells','profile')},indent=2))
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('profile');p.add_argument('--refine',type=int,default=1)
    p.add_argument('--verify');a=p.parse_args();run(a.profile,a.refine,a.verify)
