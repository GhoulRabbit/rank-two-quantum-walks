"""Independent finite checks on the large-distance construction.

Python 3.10+, standard library. The graphs in Theorem 4.2 are very
large. This checks exact character classes and small or symbolic
blocks without constructing a full adjacency matrix.
"""
from collections import Counter
from math import pi
from random import Random

def check(test):
    if not test:
        raise AssertionError('overlap check failed')

def chi(x,y):
    return 1-2*((x&y).bit_count()&1)

def gcd(a,b):
    while b:
        if a.bit_length()<b.bit_length():
            a,b=b,a
        if b:
            a^=b<<(a.bit_length()-b.bit_length())
    return a

class Binary:
    def __init__(self,p):
        self.p=p
        self.n=p.bit_length()-1
        # Check that no irreducible polynomial of degree <= n/2 divides p.
        t=2
        for i in range(1,self.n+1):
            t=self.mul(t,t)
            if i<=self.n//2:
                check(gcd(t^2,p)==1)
        check(t==2)
    def mul(self,x,y):
        z=0
        while y:
            if y&1:
                z^=x
            y>>=1
            x<<=1
            if x>>self.n:
                x^=self.p
        return z
    def frob(self,x,t):
        for _ in range(t):
            x=self.mul(x,x)
        return x

B=511*1023

def marker():
    # Each vector in the auxiliary space has two 10-bit coordinates.
    K=Binary(0x409)
    offsets=set()
    slopes=set()
    for j in range(256):
        w={x|(K.mul(x,j)<<10) for x in range(1,1024)}
        check(len(w)==1023 and w.isdisjoint(slopes))
        slopes.update(w)
        for i in range(9):
            if j<1<<i:
                label=(1<<i)//2
                offsets.update((v<<8)|label for v in w)
    check(0 not in offsets and len(offsets)==B)
    # For a nonzero auxiliary frequency, at most one of the slopes can
    # be annihilated, as any two of the subspaces span all twenty bits.
    reads={}
    counts=Counter()
    for bits in range(256):
        for hit in range(-2,256):
            # -2 is the trivial auxiliary frequency, -1 hits no slope.
            sums=[]
            for i in range(9):
                n=1<<i
                t=n if hit==-2 else int(0<=hit<n)
                sums.append(chi(bits,n//2)*(1024*t-n))
            v=sum(sums)
            check(abs(v)<=B and v%4==1)
            for sign in [-1,1]:
                check(reads.setdefault((sign*v)%1024,bits)==bits)
            counts[v]+=1
    check(len(reads)==512)
    print('Large-distance offsets:',len(offsets),'  signature cases:',sum(counts.values()))
    return reads

def rad_dim(K,coeff):
    # Row reduction of the polynomial map for the polar radical.
    piv={}
    for j in range(K.n):
        x=1<<j
        t=0
        for i,a in enumerate(coeff[1:],1):
            t^=K.mul(K.frob(a,4),K.frob(x,i+4))
            t^=K.frob(K.mul(a,x),4-i)
        while t:
            k=t.bit_length()
            if k not in piv:
                piv[k]=t
                break
            t^=piv[k]
    return K.n-len(piv)

def curves():
    rng=Random(189)
    # Boundary dimensions of the curve case for r=64.
    for p in (0x20000004b,0x1000000035,0x100000000000095):
        K=Binary(p)
        j=K.n
        check(5*j>=134 and 32<j<=56)
        dims=Counter()
        for vec in [1<<i for i in range(j,134)]+[rng.getrandbits(134) for _ in range(48)]:
            coef=[(vec>>(j*i))&((1<<j)-1) for i in range(5)]
            check(any(coef[1:]))
            d=rad_dim(K,coef)
            check(d<=8 and (d+j)%2==0)
            amp=1<<((d+j)//2)
            check(amp%1024==0 and amp<=1<<32)
            dims[d]+=1
        print('Projection to 134 bits, j=%d. Polar radical dimensions:'%j,sorted(dims.items()))

def g(x):
    return -1 if x==3 else 1

def signs(r):
    f=[g(u&3)*g((u>>2)&3)*g(u>>4) for u in range(64)]
    b=[1]+[-h for h in f[1:]]
    for _ in range(r):
        n=len(f)
        f=[z*g(u) for u in range(4) for z in f]
        b=[z*g(u) for u in range(4) for z in b]
        f[n]*=-1
        b[n*2]*=-1
    p=[int(z<0) for z in f]
    q=[int(z<0) for z in b]
    check(p[0]==q[0]==p[2*n]==0)
    p[2*n]=1
    return p,q

def transform(v):
    d=1
    while d<len(v):
        for start in range(0,len(v),d+d):
            for i in range(start,start+d):
                v[i],v[i+d]=v[i]+v[i+d],v[i]-v[i+d]
        d*=2

def diagonal():
    r=6
    p,q=signs(r)
    transform(p)
    transform(q)
    signatures=set()
    for i,(u,w) in enumerate(zip(p,q)):
        x=i&63
        s=g(x&3)*g((x>>2)&3)*g(x>>4)
        a=-4*s
        b=-a-1
        for z in range(r):
            c=(i>>(6+2*z))&3
            a,b=2*g(c)*a+chi(c,1),2*g(c)*b+chi(c,2)
        shift=0 if i else len(p)//2
        check((u,w)==(a+chi(c,2)+shift,b+shift))
        check(u%2==0 and w%4==(2+chi(c,2))%4)
        check(5*(1<<r)+1<=abs(w-u)<=11*(1<<r)-1)
        signatures.add((x,c,abs(w-u),abs(w+u)))
    check(len(signatures)==len(p))
    print('Direct diagonal transforms at r=6, signs and swaps checked:',len(signatures))

def bounds():
    for r in range(64,401):
        L=1<<r
        for k in ((r+1)//2+3,r-25):
            H=1<<k
            check(H*H>=64*L and H<=L>>25)
            check(H*(H-1)//2+B>30*L and H//2>B)
            check(8*H*B<20*L and 4*(H//2+B)**2*3<25*L*L)
            check(4*(H//2+B)**2+(11*L-1)**2<4*(30*L)**2)
        check((1<<28)*(1<<(r-8))<64*L**2)
        check(B*B<L and 16*16*(1<<(r-8))<=L)
    for d in [1,2]:
        R=5*d
        val=8*d*R**2-2*pi*sum((R-i)**2 for i in range(1,R,2))
        print('Overlap lower estimate d=%d: %.10f'%(d,val))
    print('All overlap checks passed.')

if __name__=='__main__':
    marker()
    diagonal()
    curves()
    bounds()
