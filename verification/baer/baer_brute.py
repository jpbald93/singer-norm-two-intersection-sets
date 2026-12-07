#!/usr/bin/env python3
"""Independent brute-force check of the Baer proposition for s=4 and s=9.

Works in the full multiplicative group E^* = <w> of E = F_{s^6}: every nonzero
element is w^e.  Points of PG(2,s^2) are the classes of E^* modulo B^* =
<w^{L_B}>, so a point is labelled by e mod L_B.  A line is c*l_1; its points
are (log c + log y) mod L_B for the s^2+1 points y of l_1.  The set
nu^{-1}(U) is the set of points whose norm class e*(s^3+1)/L_K mod N lies in U.
Then every line is intersected with that set directly.
"""
import sys, time
from sympy import factorint

def to_digits(a,p,n):
    d=[]
    for _ in range(n):
        d.append(a%p); a//=p
    return d

def mul_gen(a,b,p,f,n):
    A=to_digits(a,p,n); B=to_digits(b,p,n)
    R=[0]*(2*n-1)
    for i,ai in enumerate(A):
        if ai:
            for j,bj in enumerate(B):
                if bj:
                    R[i+j]=(R[i+j]+ai*bj)%p
    for i in range(2*n-2,n-1,-1):
        c=R[i]
        if c:
            R[i]=0
            for j in range(n):
                if f[j]:
                    R[i-n+j]=(R[i-n+j]-c*f[j])%p
    return sum(R[i]*p**i for i in range(n))

def mul2(a,b,f,n):
    r=0;x=a;y=b
    while y:
        if y&1: r^=x
        y>>=1;x<<=1
    for i in range(2*n-2,n-1,-1):
        if (r>>i)&1:
            r^=f<<(i-n)
    return r&((1<<n)-1)

def fpow(a,e,p,f,n):
    mul=(lambda u,v: mul2(u,v,f,n)) if p==2 else (lambda u,v: mul_gen(u,v,p,f,n))
    r=1
    while e:
        if e&1: r=mul(r,a)
        a=mul(a,a); e>>=1
    return r

def primitive_poly(p,n):
    import random
    rng=random.Random(99+s)
    N=p**n-1; fac=list(factorint(N)); x=p
    while True:
        c=[rng.randrange(p) for _ in range(n)]+[1]
        if c[0]==0: continue
        f=sum(ci<<i for i,ci in enumerate(c)) if p==2 else c
        if fpow(x,N,p,f,n)!=1: continue
        if all(fpow(x,N//q,p,f,n)!=1 for q in fac):
            return f

def check(s):
    t=int(round(s**0.5)); assert t*t==s
    fs=factorint(s); p=list(fs)[0]; e=fs[p]
    n=6*e; b=2*e; m=3*e
    N=s*s+s+1
    one=1; x=p
    f=primitive_poly(p,n)
    mul=(lambda u,v: mul2(u,v,f,n)) if p==2 else (lambda u,v: mul_gen(u,v,p,f,n))
    add=(lambda u,v: u^v) if p==2 else (lambda u,v: sum(((to_digits(u,p,n)[i]+to_digits(v,p,n)[i])%p)*p**i for i in range(n)))
    sub=(lambda u,v: u^v) if p==2 else (lambda u,v: sum(((to_digits(u,p,n)[i]-to_digits(v,p,n)[i])%p)*p**i for i in range(n)))

    E=p**n-1; LB=E//(p**b-1); LK=E//(p**m-1)
    # full log table: w = x, x^e enumerated
    log={}
    cur=1
    for k in range(E):
        log[cur]=k
        cur=mul(cur,x)
    assert len(log)==E

    # line l_1
    u1=sub(fpow(x,p**b,p,f,n),x)
    u2=sub(fpow(x,p**(2*b),p,f,n),x)
    # B elements: powers of beta = x^{LB}
    beta=fpow(x,LB,p,f,n)
    Bels=[0]; cur=1
    for _ in range(p**b-1):
        Bels.append(cur); cur=mul(cur,beta)
    reps=[add(u1,mul(lam,u2)) for lam in Bels]+[u2]
    line_logs=[log[z]%LB for z in reps]
    assert len(set(line_logs))==s*s+1

    # K = nu^{-1}(U): U = subgroup of order t^2+t+1 of A = <gamma>, gamma=w^LK;
    # class exponent of an element w^ee is (ee mod ...) -> log_gamma = ee/LK,
    # class exponent mod N.
    step=t*t-t+1
    U={(j*step)%N for j in range(t*t+t+1)}
    pts=set()
    for ee in range(E):
        if (ee*(s**3+1))%E % LK != 0:
            raise RuntimeError("norm not in K")
        k=((ee*(s**3+1))%E)//LK % N
        if k in U:
            pts.add(ee%LB)
    # every line c*l_1, c in G
    counts=[]
    for c in range(LB):
        counts.append(sum(1 for a in line_logs if (a+c)%LB in pts))
    vals=sorted(set(counts))
    ok = vals==[t+1,s+t+1]
    print(f"brute s={s}: |points|={len(pts)} expected={(t*t+t+1)*(s*s-s+1)}; "
          f"lines={len(counts)}; counts={vals} -> {'OK' if ok else 'FAIL'}",flush=True)
    return ok

if __name__=="__main__":
    for s in [int(a) for a in sys.argv[1:]] or [4,9]:
        check(s)
