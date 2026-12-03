# Non-representation certificate: H_D(p) = alpha + beta p + sum_d gamma_d h_d(p) has no solution with constant
# rational coefficients on p = 3 mod 8, nor on p = 7 mod 8 (d in Paper III's seventeen values).
from math import gcd, isqrt
from fractions import Fraction
DS=[1,2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26]
def classno(D):
    n=0; a=1
    while 3*a*a<=-D:
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a): continue
            c=(b*b-D)//(4*a)
            if c<a: continue
            if b<0 and c==a: continue
            if gcd(gcd(a,abs(b)),c)!=1: continue
            n+=1
        a+=1
    return n
def fund(m):  # m squarefree positive, field Q(sqrt(-m))
    return -m if (-m)%4==1 else -4*m
def sqfree(n): return all(n%(q*q) for q in range(2,isqrt(n)+1))
def leg(a,p): r=pow(a%p,(p-1)//2,p); return 0 if r==0 else (1 if r==1 else -1)
def H(p,D): return sum(leg(x**3+D*x,p) for x in range(1,(p+1)//2))
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for i in range(n):
        piv=next((r for r in range(i,n) if M[r][i]!=0),None)
        if piv is None: return 0
        if piv!=i: M[i],M[piv]=M[piv],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
isprime=lambda n: n>1 and all(n%q for q in range(2,isqrt(n)+1))
for cls in (3,7):
    ps=[p for p in range(29,5000) if isprime(p) and p%8==cls and all(sqfree(d*p) for d in DS)][:20]
    hrows=[[classno(fund(d*p)) for d in DS] for p in ps]
    for D in (1,-1):
        M=[[1,p]+hr+[H(p,D)] for p,hr in zip(ps,hrows)]
        print("p=%d mod 8, H_%d: primes %d..%d, det = %s"%(cls,D,ps[0],ps[-1],det(M)))
