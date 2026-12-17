"""Reconstruct the extra connection offsets and check all marker frequencies.

Use Python 3.10 or later. The auxiliary positions have only their second
input bit free. The two summands have frequency domains of sizes 2^20
and 2^18. This covers the full 2^26 grid without storing that array.
Every other character bit is irrelevant to the bounded correction.
"""
from collections import Counter
from math import pi, sqrt
from verify_walk import F, D, ORD, S, BETA, chi, sign, seed, check, walsh_in_place

def mult(a,b):
    # Carryless multiplication modulo X^6+X+1.
    z=0
    for _ in range(6):
        if b&1:
            z^=a
        b>>=1
        a<<=1
        if a&64:
            a^=67
    return z

def spaces():
    slopes=[]
    seen=set()
    for j in range(63):
        line=[x | (mult(j,x)<<6) for x in range(64)]
        check(len(set(line))==64 and line[0]==0 and seen.isdisjoint(line))
        check(all((line[x]^line[y])==line[x^y] for x in line_ids for y in line_ids))
        seen.update(line[1:])
        slopes.append(line[1:])
    return slopes

line_ids=range(64)
def tail_sign(z):
    ans=1
    for j in range(4):
        ans*=ORD[(z>>(2*j))&3]
    return ans

def tail_coeffs():
    # V = beta_r + ghat_r * (beta_{r-1} + ...).
    # Compute in the group ring. Multiplication uses XOR convolution.
    v={2:1}
    for j in range(1,4):
        next_v=Counter({2<<(2*j):1})
        for i,c in v.items():
            for t,h in enumerate(ORD):
                next_v[i^(t<<(2*j))]+=c*h
        v=next_v
    d=Counter({128:-1})
    for i,h in v.items():
        for j,s in v.items():
            d[128^i^j]+=2*h*s
    return d

def fixed_coeffs():
    yield from ((0,z,c) for z,c in tail_coeffs().items() if c)
    for y in line_ids:
        if (D>>y)&1:
            yield y,128,-2*sign(F,y)

def physical(y,w,z,k=22,r=44):
    """Full label, with 12 protected letters at positions k+1,...,k+12."""
    check(k>=22 and r>=k+22 and 0<w<4096)
    middle=sum(((w>>j)&1)<<(2*j+1) for j in range(12))
    return y | (middle<<(6+2*k)) | (z<<(6+2*(r-4)))

def actual_F(j):
    """Evaluate F at a single offset from the toggles defining F_r."""
    y=j&63
    value=sign(F,y)
    had_one=bool(y)
    j>>=6
    while j:
        t=j&3
        value*=ORD[t]
        if t==1 and not had_one:
            value*=-1
        had_one=had_one or bool(t)
        j>>=2
    return value

def reconstruct():
    lines=spaces()
    visited=set()
    tail=[0]*(4096*256)
    head=[0]*(4096*64)
    for y,z,c in fixed_coeffs():
        f=sign(F,y)*tail_sign(z)
        m=(-c*f)%64
        for line in lines[:m]:
            for w in line:
                j=physical(y,w,z)
                check(j not in visited and j>>(6+44) and j>0)
                visited.add(j)
                s=actual_F(j)
                check(s==f)
                if y:
                    check(z==128)
                    head[(w<<6)|y]=s
                else:
                    tail[(w<<8)|z]=s
    check(len(visited)==282807)
    print('Distinct new offsets at k=22, r=44:',len(visited))
    # At all other admissible parameters the nonzero auxiliary and tail
    # letters are unchanged. Additional all-zero letters contribute +1.
    return tail,head

def frequency(x):
    b=0
    for j in range(4):
        t=(x>>(2*j))&3
        b=2*S[t]*b+BETA[t]
    return b

def verify():
    tail,head=reconstruct()
    walsh_in_place(tail)
    walsh_in_place(head)
    rows=seed()
    for z in range(256):
        goal=chi(z,128)*(2*frequency(z)**2-1)
        check(all((tail[(w<<8)+z]-goal)%64==0 for w in range(4096)))
    for x,(_,_,d) in enumerate(rows):
        check(all((head[(w<<6)+x]+2*d)%64==0 for w in range(4096)))
    # The factor multiplying head is the last character beta.
    print('Full signed offset transforms verified:',len(tail),'+',len(head),'entries.')
    print('All 67108864 combined frequency choices covered.')
    # Reconstruct the discriminant residue from checked transform values.
    # The low four bits of v depend only on the final four letters.
    decode={}
    for x,(_,_,d) in enumerate(rows):
        for z in range(256):
            beta=chi(z,128)
            v=frequency(z)
            delta=tail[z]+beta*head[x]
            residue=(delta*delta+4*v*v)%128
            check(residue==((1-2*d)**2+4)%128)
            check(delta%4==(-beta)%4)
            check(decode.setdefault(residue,d)==d)
    print('Discriminant residue to signed seed coefficient:',sorted(decode.items()))
    check(len(decode)==len(set(d for _,_,d in rows)))
    check(4*11*282807 < 16*2**22 and 2*282807<2**22)
    # The larger bound in the proof needs no computer enumeration.
    B=(256+63)*63**2
    check(4*11*B < 16*2**22 and 2*B<2**22)
    for sides,R in ((1,5),(2,10)):
        penalty=sum((R-i)**2 for i in range(1,R,2))
        lower=4*sides*R*R/3-pi/(2*sqrt(2))*penalty
        print('Weighted lattice estimate d=%d: %.10f'%(sides,lower))
    print('All marker checks passed.')

if __name__=='__main__':
    verify()
