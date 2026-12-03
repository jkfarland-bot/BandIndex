# Check: H_D(p) = (1/M) sum_{phi even} Fhat_D(phi) (conj(xi(2)) - 2) B_{1,xi},  xi = chi2 phi^2,
# Fhat_D(phi) = sum_{r QR} chi2(r+D) conj(phi(r)),  M = (p-1)/2, p = 3 mod 4.
import numpy as np, cmath, math
from cert import classno, fund
print("class number spot checks h(-23),h(-47),h(-20),h(-31):",classno(-23),classno(-47),classno(-20),classno(-31))
def prim_root(p):
    fac=[q for q in range(2,p) if (p-1)%q==0 and all(q%r for r in range(2,q))]
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in fac))
for p in [7,11,19,23,31,43,47,59,67,71,79,83]:
    g=prim_root(p); lg={}; x=1
    for j in range(p-1): lg[x]=j; x=x*g%p
    M=(p-1)//2; chi2=lambda a: 0 if a%p==0 else (1 if lg[a%p]%2==0 else -1)
    R=[r for r in range(1,p) if lg[r]%2==0]
    for D in (1,-1):
        Hd=sum(chi2(x**3+D*x) for x in range(1,M+1)); tot=0
        for k in range(0,p-1,2):           # even characters phi(g)=e(k/(p-1))
            phi=lambda a: cmath.exp(2j*math.pi*k*lg[a%p]/(p-1))
            F=sum(chi2(r+D)*phi(r).conjugate() for r in R)
            xi=lambda a: 0 if a%p==0 else chi2(a)*phi(a)**2
            B=sum(xi(a)*a for a in range(1,p))/p
            tot+=F*(xi(2).conjugate()-2)*B
        tot/=M
        assert abs(tot-Hd)<1e-8, (p,D,tot,Hd)
print("spectral formula verified for 12 primes, D = +-1")
