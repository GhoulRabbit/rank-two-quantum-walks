"""Exact enumeration of connected bipartite graphs up to order eight.

For a real symmetric adjacency matrix A, the diagonals of the real symmetric
commutant span the products of pairs from a common eigenspace. If R records
the upper triangle of XA-AX for symmetric variable X, projection of ker R
on the diagonal has dimension n-rank R+rank R_off by rank-nullity.
All elimination is over the rationals using only integer row operations.
"""
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd

def rank(rows):
    basis={}
    for r in rows:
        while any(r):
            j=next(j for j,c in enumerate(r) if c)
            if j not in basis:
                basis[j]=r
                break
            u=basis[j]
            r=[u[j]*x-r[j]*y for x,y in zip(r,u)]
            g=gcd(*r)
            if g>1:
                r=[v//g for v in r]
    return len(basis)

def mixing_rank(A):
    n=len(A)
    off=list(combinations(range(n),2))
    pairs=off+[(i,i) for i in range(n)]
    pos={p:j for j,p in enumerate(pairs)}
    R=[]
    for i,j in off:
        r=[0]*len(pairs)
        for k in range(n):
            r[pos[min(i,k),max(i,k)]]+=A[k][j]
            r[pos[min(k,j),max(k,j)]]-=A[i][k]
        R.append(r)
    return n-rank(R)+rank(r[:len(off)] for r in R)

def adjacent(p,rows):
    n=len(rows)+p
    A=[[0]*n for _ in range(n)]
    for j,mask in enumerate(rows,p):
        for i in range(p):
            A[j][i]=A[i][j]=(mask>>i)&1
    return A

def connected(A):
    seen={0}
    todo=[0]
    while todo:
        for k,x in enumerate(A[todo.pop()]):
            if x and k not in seen:
                seen.add(k)
                todo.append(k)
    return len(seen)==len(A)

def canonical(p,rows):
    def images(data):
        for perm in permutations(range(p)):
            yield tuple(sorted(sum(((m>>i)&1)<<perm[i] for i in range(p)) for m in data))
    out=min(images(rows))
    if len(rows)==p:
        tr=[sum(((m>>i)&1)<<j for j,m in enumerate(rows)) for i in range(p)]
        out=min(out,min(images(tr)))
    return out

def main():
    hits={}
    total=0
    for n in range(2,9):
        for p in range(1,n//2+1):
            for rows in combinations_with_replacement(range(1,1<<p),n-p):
                A=adjacent(p,rows)
                if not connected(A):
                    continue
                total+=1
                if mixing_rank(A)==2:
                    key=(n,p,canonical(p,rows))
                    hits[key]=(n-rank(A),tuple(sorted(map(sum,A))))
    print('Connected row multisets tested:',total)
    print('Order, smaller side, canonical row masks, nullity, sorted degrees')
    for (n,p,rows),(nullity,degrees) in sorted(hits.items()):
        print(n,p,rows,nullity,degrees)
    assert sorted((n,p,b) for (n,p,_),(b,_) in hits.items() if b)==[(3,1,1),(4,2,2)]
    print('Distinct bipartite rank-two graphs through order eight:',len(hits))

if __name__=='__main__':
    main()
