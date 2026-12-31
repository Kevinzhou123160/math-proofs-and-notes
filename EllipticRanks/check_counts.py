"""Exact, dependency-free checks of the finite examples in MO462632.zh.md.

The general theorem is a mathematical argument. These tests check only the
changes of variables, the finite counts, and elementary necessary conditions.
"""
from math import isqrt

def roots(n):
    if n < 0:
        return ()
    t = isqrt(n)
    return () if t*t != n else ((0,) if t == 0 else (t,-t))

def around(n):
    t = isqrt(n)
    return range(-t,t+1)

def parity_counts(p):
    ans=[set(),set()]
    for z in around(p//6):
        for y in around((p-6*z*z)//2):
            if (y-z)%2:continue
            for x in roots(p-2*y*y-6*z*z):
                ans[z%2].add((x,y,z))
    return ans

def original_forms(p):
    # The first form is diagonal. For the second one, the completed
    # squares bound |w| <= sqrt(p/6) and |u|,|v| <= sqrt(p).
    # Evaluate the original polynomial independently of that substitution.
    even=set()
    for w in around(p//24):
        for v in around((p-24*w*w)//8):
            for u in roots(p-24*w*w-8*v*v):even.add((u,2*v,2*w))
    odd=set()
    for w in around(p//6):
        for v in around(p):
            for u in around(p):
                if 4*u*u+8*v*v+9*w*w+8*v*w+4*w*u==p:
                    odd.add((2*u+w,2*v+w,w))
    return even,odd

def isprime(p):
    return p>1 and not any(p%d==0 for d in range(2,isqrt(p)+1))

def represented(p,d):
    return any(roots(p-d*b*b) for b in range(isqrt(p//d)+1))

for p,expected in [(73,(8,16)),(193,(16,32)),(313,(24,24))]:
    assert isprime(p) and p%24==1 and represented(p,3)
    a,b=parity_counts(p)
    assert (a,b)==original_forms(p)
    assert (len(a),len(b))==expected
    print(p, len(a),len(b), 'difference',len(a)-len(b))
assert represented(193,144)

seen=0
for p in range(7,40000,6):
    if not isprime(p):continue
    assert represented(p,72)==(p%24==1)
    if p%24==1:
        seen+=1
        assert represented(p,144)==(pow(3,(p-1)//4,p)==1)
        c,d=parity_counts(p)
        if len(c)==len(d):
            assert represented(p,144)
print('Checked all',seen,'primes p = 1 mod 24 below 40000.')
