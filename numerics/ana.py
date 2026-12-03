import numpy as np, itertools
d=np.loadtxt('hj_all.txt',dtype=np.int64); p,H1,Hm,h=d.T
leg2=np.where(p%8==7,1,-1)
print("primes",len(p),"max",p.max())
print("H1 = h mod 4:",np.all((H1-h)%4==0),"  Hm = h+1 mod 4:",np.all((Hm-h-1)%4==0))
c=(Hm-((p+3)//2+leg2*h))%8; print("Hm.4 (mod 8) failures:",np.sum(c!=0))
c16=(Hm-((p+3)//2+leg2*h))%16; print("  residue mod 16 of Hm-(...):",np.unique(c16,return_counts=True))
# does H1 mod 8 follow from (p mod 32, h mod 16)?
def determined(target,keys):
    tab={}
    bad=0
    for k,t in zip(zip(*keys),target):
        if k in tab and tab[k]!=t: bad+=1
        tab.setdefault(k,t)
    return bad,len(tab)
for name,T in [("H1 mod 8",H1%8),("Hm mod 16",Hm%16)]:
    for keys,kn in [((p%16,h%8),"p16,h8"),((p%32,h%16),"p32,h16"),((p%64,h%32),"p64,h32")]:
        b,n=determined(T,keys); print("%s from (%s): conflicts %d, cells %d"%(name,kn,b,n))
# H1 mod 8 vs Hm mod 8 relation?
b,n=determined(H1%8,(Hm%8,p%16,h%8)); print("H1 mod 8 from (Hm mod 8, p16, h8): conflicts",b)
for r in (3,7):
    m=p%8==r; print("p=%d mod 8: H1-h mod 8 distribution"%r,np.unique((H1[m]-h[m])%8,return_counts=True))
print("means: H1/sqrt p %.4f  Hm/sqrt p %.4f  std %.4f %.4f"%((H1/np.sqrt(p)).mean(),(Hm/np.sqrt(p)).mean(),(H1/np.sqrt(p)).std(),(Hm/np.sqrt(p)).std()))
