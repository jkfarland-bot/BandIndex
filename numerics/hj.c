// Half-range Jacobsthal sums H_D(p) = sum_{x=1}^{(p-1)/2} ((x^3+Dx)/p), D=1,-1, p = 3 mod 4 in [lo,hi).
// Output: p H1 Hm1 h(-p)   with h(-p) = S/(2-(2/p)), S = sum_{x<p/2} (x/p).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){ long lo=atol(v[1]),hi=atol(v[2]);
  char *sv=calloc(hi,1); for(long i=2;i*i<hi;i++) if(!sv[i]) for(long j=i*i;j<hi;j+=i) sv[j]=1;
  signed char *L=malloc(hi);
  for(long p=lo;p<hi;p++){ if(p<7||sv[p]||p%4!=3) continue;
    for(long i=0;i<p;i++) L[i]=-1; L[0]=0;
    for(long x=1;x<=p/2;x++) L[(x*x)%p]=1;
    long H1=0,Hm=0,S=0;
    for(long x=1;x<=(p-1)/2;x++){ long x2=(x*x)%p; S+=L[x];
      long a=(x*((x2+1)%p))%p, b=(x*((x2+p-1)%p))%p; H1+=L[a]; Hm+=L[b]; }
    long two=(p%8==7)?1:-1; long h=S/(2-two);
    printf("%ld %ld %ld %ld\n",p,H1,Hm,h);
  }
  return 0;}
