// Check of the proof of the mod 8 law for H_{-1}: for p = 3 mod 4, with chi the Legendre symbol and M=(p-1)/2,
//  a_minus = #{y in [1,M-1]: chi(y)=chi(y+1)=-1}, a_plus = #{y in [1,M]: chi(y)=chi(y+1)=-1},
//  t = #{x in [2,M]: chi(x-1)=chi(x)=chi(x+1)=-1}, c = #{x in [1,M]: chi(x)=-1, chi(x^2-1)=-1}.
// Claims: a_plus = a_minus; c = 2(a_minus - t); H_{-1} = S - M + 4c with S = sum_{x<=M} chi(x);
//         H_{-1} = (p+3)/2 + (2/p) h(-p) mod 8 with h(-p) = S/(2-(2/p)).
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**v){ long lo=atol(v[1]),hi=atol(v[2]); char*sv=calloc(hi,1);
 for(long i=2;i*i<hi;i++) if(!sv[i]) for(long j=i*i;j<hi;j+=i) sv[j]=1;
 signed char*L=malloc(hi); long n=0,b1=0,b2=0,b3=0,b4=0,ceven=0;
 for(long p=lo;p<hi;p++){ if(p<7||sv[p]||p%4!=3) continue;
  for(long i=0;i<p;i++) L[i]=-1; L[0]=0; for(long x=1;x<=p/2;x++) L[x*x%p]=1;
  long M=(p-1)/2, am=0, ap=0, t=0, c=0, S=0, H=0;
  for(long y=1;y<=M;y++){ S+=L[y];
    if(L[y]==-1&&L[y+1]==-1){ ap++; if(y<=M-1) am++; }
    if(y>=2&&L[y-1]==-1&&L[y]==-1&&L[y+1]==-1) t++;
    long q=(y*y-1)%p; if(L[y]==-1&&L[q]==-1) c++;
    long b=(y*((y*y+p-1)%p))%p; H+=L[b]; }
  long two=(p%8==7)?1:-1, h=S/(2-two);
  n++; if(ap!=am) b1++; if(c!=2*(am-t)) b2++; if(H!=S-M+4*c) b3++;
  if((((H-((p+3)/2+two*h))%8)+8)%8) b4++; if(c%2==0) ceven++; }
 printf("[%ld,%ld): primes %ld | a+!=a- %ld | c!=2(a--t) %ld | H!=S-M+4c %ld | mod8 law fails %ld | c even %ld\n",lo,hi,n,b1,b2,b3,b4,ceven); return 0;}
