"""Integer tests for the two-layer graphs. Python 3.10+, standard library.

Bit order is seed first, then two bits at a time, least significant first.
The final graph is specified by three sets of XOR offsets. A block is
circulant on the elementary abelian two-group, so no dense n by n matrix
is needed. The reported means use floating point only after all tests.
"""
from math import fsum, log
from itertools import product
from collections import Counter

F=0x5f046ccf4e365058
G=0x877778887888788e
D=0x3d3624ea819dd59e
ORD=(1,1,1,-1)
ALT=(1,-1,1,1)
S=(1,1,1,-1)
T=(1,1,-1,1)
ALPHA=(1,-1,1,-1)
BETA=(1,1,-1,-1)

def check(cond):
    if not cond:
        raise AssertionError("integer certificate failed")

def chi(x,y):
    return -1 if (x&y).bit_count()%2 else 1

def sign(mask,y):
    return 1-2*((mask>>y)&1)

def seed():
    rows=[]
    for x in range(64):
        A=sum(chi(x,y)*sign(F,y) for y in range(64))
        B=sum(chi(x,y)*sign(G,y) for y in range(64))
        d=sum(chi(x,y)*sign(F,y) for y in range(64) if D>>y&1)
        check(A%4==B%4==0 and 4<=abs(B)<=12 and d%2==1 and abs(d)<=11)
        rows.append((-A//2,-B//2,d))
    U=set(rows)
    check((F|G|D)&1==0)
    check(len({(a,b,abs(d)) for a,b,d in rows})==64)
    check(all((a,-b,d) not in U and (-a,b,-d) not in U for a,b,d in rows))
    return rows

def walsh_in_place(values):
    half=1
    n=len(values)
    while half<n:
        for start in range(0,n,2*half):
            for i in range(start,start+half):
                x,y=values[i],values[i+half]
                values[i],values[i+half]=x+y,x-y
        half*=2

def offsets(r,k):
    """Return length-N 0/1 indicator lists for P,Q,R in the paper."""
    check(1<=k<r)
    f=[sign(F,x) for x in range(64)]
    g=[sign(G,x) for x in range(64)]
    for j in range(1,r+1):
        n=len(f)
        f=[v*z for v in ORD for z in f]
        g=[v*z for v in (ALT if j==k else ORD) for z in g]
        check(f[n]==g[2*n]==1)
        f[n]=g[2*n]=-1
    n=len(f)
    p=[int(x<0) for x in f]
    q=[int(x<0) for x in g]
    t=p.copy()
    for x in range(64*4**k):
        if D>>(x&63)&1:
            t[x]^=1
    check(t[n//2]==0 and t[0]==0 and p[0]==0)
    t[n//2]=1
    return p,q,t

def walk_rows(r,k,rows):
    """A second construction of the blocks, this time by recurrence."""
    a,b,d=map(list,zip(*rows))
    for j in range(1,r+1):
        a=[2*u*z+t for u,t in zip(S,ALPHA) for z in a]
        b=[2*u*z+t for u,t in zip(T if j==k else S,BETA) for z in b]
        d=([2*u*z for u in S for z in d] if j<=k else d*4)
    for i,(u,v,w) in enumerate(zip(a,b,d)):
        shift=0 if i else len(d)//2
        yield u+shift,v+shift,w+BETA[i//(len(d)//4)]

def case(r,k,expected_collisions,rows):
    p,q,t=offsets(r,k)
    for x in (p,q,t):
        walsh_in_place(x)
    signals=set()
    n=64*4**r
    H=2**k
    L=2**r
    seen=Counter()
    def run():
        for i,(u,v,d) in enumerate(walk_rows(r,k,rows)):
            check((u,v,u+d)==(p[i],q[i],t[i]))
            check(u%2==v%2==d%2==1)
            check(H-1<=abs(d)<=11*H+1)
            check((L+1<=abs(v)<=7*L-1) if i else abs(v)>=32*L*L-7*L+1)
            sig=abs(2*u+d),4*v*v+d*d
            check(sig[1]%8==5)
            if (r,k)==(6,2) and i in (15396,35348):
                check((2*u+d,sig[1])==(-613,23341))
            signals.add(sig)
            seen[i%64,v-(n//2 if i==0 else 0)]+=1
            yield d*d/sig[1]
    mean=fsum(run())/n
    check(n-len(signals)==expected_collisions)
    for i,(_,b,_) in enumerate(rows):
        for j in range(L):
            V=(abs(b)-1)*L+2*j+1
            actual=seen[i,V],seen[i,-V]
            check(actual==((j+1,j) if b>0 else (L-j-1,L-j)))
    print('r=%d k=%d N=%d characters, repeated signatures beyond the first: %d'%(r,k,n,expected_collisions))
    if expected_collisions==0:
        print('  bipartite order=%d  eta=%.12g  scaled eta=%.12g'%(4*n,mean,mean*(L/H)**2))

def finite_obstructions(ell):
    """All forbidden residues for the divisor test at a fixed difference ell."""
    for w in range(4*2**ell+1,28*2**ell):
        yield w

def passes(k,ell,full=False):
    """When full is true, check every integer in the stated divisor test.
    Otherwise check the smaller set of m,c arising from odd E,E'."""
    if full:
        pairs=product(range(1,12),range(-11,12))
    else:
        pairs=sorted({((j-i)//2,(j+i)//2) for i in range(-11,12,2)
                      for j in range(i+2,12,2)})
    vals=[m*((1<<k)*c+1) for m,c in pairs]
    return not any(z%w==0 for w in finite_obstructions(ell) for z in vals)

def main():
    initial=seed()
    print('64 seed rows checked by signed sums. Key injectivity and X,Z exclusions hold.')
    for r,k,miss in [(5,1,0),(6,1,0),(6,2,196),(7,2,0)]:
        case(r,k,miss,initial)
    for k in [1,2,5]:
        coeff=[]
        for _,b,d in initial:
            c=abs(b)
            l=log((c+1)/(c-1))
            i=(l-2/(c+1))/8 if b>0 else (2/(c-1)-l)/8
            coeff.append(i*(d*d+4**(-k)))
        print('k=%d  limiting scaled eta=%.12g'%(k,fsum(coeff)/64))
    # The functions for the two regimes are sufficient conditions.
    # Show a few switch times that pass the finite arithmetic test.
    good=[k for k in range(1,14) if passes(k,7,True)]
    check(len(good)>0)
    print('ell=7  full divisor test, passing k among 1 through 13:',good)
    print('All integer checks passed.')

if __name__=='__main__':
    main()
