"""Exact checks of the BandIndex statements, independent of the Lean proofs.

For odd m < 2000: reflection, the parity sum, the alternating sum of floor(sqrt(jm)).
For primes 5 <= p < 10000, with b(n) = floor(n^2/p), (./p) the Legendre symbol, kappa = sum_{n<=(p-1)/4} (n/p),
H = sum_{n<=(p-1)/2} (n/p), hB = -(1/p) sum_{a<p} a (a/p), m_j = #{0<n<p: b(n) = j mod 4}, T = sum i^{b(n)}:
the counts and T (both classes), H = 0 or H = (2-(2/p)) hB, 2 kappa = (1+(2/p)) H, the congruence 2 kappa = (p-1)/2 mod 4,
the contact k^2 mod 4p = p (b(k) mod 4) + (k^2 mod p), and for p = 3 mod 4 the Jacobsthal reductions, the exact mod 8
formula and the congruences modulo 4 and 8.
"""
from math import isqrt
def primes(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,isqrt(N)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
IP=[1,1j,-1,-1j]
bad={}; cnt={}
def chk(name,ok):
    cnt[name]=cnt.get(name,0)+1
    if not ok: bad[name]=bad.get(name,0)+1
for m in range(1,2000,2):
    if m>1:
        chk("reflection",all(((m-n)**2)//m+2*n == m+(n*n)//m for n in range(1,m+1)))
        chk("parity sum",sum((-1)**((n*n)//m) for n in range(1,m))==0)
    chk("alternating sqrt sum",sum((-1)**(j+1)*isqrt(j*m) for j in range(1,m+1))==(m+1)//2)
for p in primes(10000):
    if p<5: continue
    L=[0]+[-1]*(p-1)
    for x in range(1,p): L[x*x%p]=1
    leg=lambda a: L[a%p]
    K=(p-1)//2
    kap=sum(leg(n) for n in range(1,(p-1)//4+1)); H=sum(leg(n) for n in range(1,K+1))
    S=sum(a*leg(a) for a in range(1,p)); assert S%p==0; hB=-S//p; e2=leg(2)
    b=[(n*n)//p for n in range(p)]
    mj=[sum(1 for n in range(1,p) if b[n]%4==j) for j in range(4)]
    T=sum(IP[b[n]%4] for n in range(1,p))
    chk("collapse",all((b[n]-p*(n*n-(n*n%p)))%4==0 for n in range(1,p)))
    chk("contact",all((k*k)%(4*p)==p*(b[k]%4)+(k*k)%p for k in range(1,p)))
    chk("counts sum",mj[0]+mj[2]==K==mj[1]+mj[3])
    if p%4==1:
        chk("H = 0",H==0)
        chk("counts p=1(4)",2*mj[0]==K+2*kap and 2*mj[2]==K-2*kap and 2*mj[1]==K==2*mj[3])
        chk("T p=1(4)",T==2*kap)
        chk("2kappa = (p-1)/2 mod 4",(2*kap-K)%4==0)
    else:
        chk("2kappa = (1+(2/p))H",2*kap==(1+e2)*H)
        chk("H = (2-(2/p))hB",H==(2-e2)*hB)
        chk("counts p=3(4)",2*mj[0]==K+H and 2*mj[2]==K-H and 2*mj[1]==K+1 and 2*mj[3]==K-1)
        chk("T p=3(4)",T==(2-e2)*hB+1j)
        N=[x for x in range(1,K+1) if leg(x)==-1]
        H1=sum(leg(x**3+x) for x in range(1,K+1)); Hm=sum(leg(x**3-x) for x in range(1,K+1))
        chk("reduction D=1",H1==-1-2*sum(leg(x*x+1) for x in N))
        chk("reduction D=-1",Hm==-2*sum(leg(x*x-1) for x in N))
        nu2=sum(1 for y in range(1,K) if leg(y)==-1 and leg(y+1)==-1)
        nu3=sum(1 for x in range(2,K) if leg(x-1)==leg(x)==leg(x+1)==-1)
        chk("exact mod 8 formula",Hm==H-K+8*(nu2-nu3))
        chk("mod 8 law",(Hm-(p+3)//2-e2*hB)%8==0)
        chk("mod 4 laws",(H1-hB)%4==0 and (Hm-hB-1)%4==0)
# the classical identifications (Dirichlet), quoted in the paper: hB = h(-p) for p = 3 mod 4, 2 kappa = h(-4p) for p = 1 mod 4
from math import gcd
def classno(D):
    n=0; a=1
    while 3*a*a<=-D:
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a): continue
            c=(b*b-D)//(4*a)
            if c<a or (b<0 and c==a) or gcd(gcd(a,abs(b)),c)!=1: continue
            n+=1
        a+=1
    return n
for p in primes(3000):
    if p<5: continue
    L=[0]+[-1]*(p-1)
    for x in range(1,p): L[x*x%p]=1
    if p%4==3:
        chk("hB = h(-p) [classical]",-sum(a*L[a] for a in range(1,p))//p==classno(-p))
    else:
        chk("2 kappa = h(-4p) [classical]",2*sum(L[n] for n in range(1,(p-1)//4+1))==classno(-4*p))
for k in cnt: print(f"{k}: {cnt[k]} cases, failures {bad.get(k,0)}")
