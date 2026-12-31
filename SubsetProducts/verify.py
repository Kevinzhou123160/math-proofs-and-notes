"""Independent exact sanity checks for ThirdTerm.md (not needed for proof)."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
from random import Random


def degrees(edges, n):
    deg = [0]*n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def verify_orientation(edges, n, deg):
    # Enumerate every orientation directly. Parallel edges have independent bits.
    m = len(edges)
    balanced = Counter()
    for mask in range(1 << m):
        x = [0]*n
        for i, edge in enumerate(edges):
            x[edge[(mask >> i) & 1]] += 1
        if all(abs(2*a-b) <= 1 for a,b in zip(x,deg)):
            balanced[tuple(x)] += 1
    a = sum(d % 2 for d in deg)
    completions = prod(factorial((d+1)//2) for d in deg)
    local = prod(factorial(d)//(2**(d//2)*factorial(d//2)) for d in deg)
    assert sum(balanced.values())*completions >= (1 << (a//2))*local
    count = max(balanced.values())
    # No floating point or logarithm in either of these tests.
    assert count*2**m >= prod(comb(d,d//2) for d in deg)
    assert count * 8**(m-n) >= 9**(m-n)


def orientation_test():
    total = 0
    masks = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for m in range(n, 9 if n <= 4 else 8):
            for edges in combinations_with_replacement(pairs, m):
                deg = degrees(edges,n)
                if min(deg) >= 2:
                    verify_orientation(edges,n,deg)
                    masks += 1 << m
                    total += 1
    print("orientation graphs:",total,"orientations:",masks)


def sieve(n):
    sp = list(range(n+1))
    for p in range(2,n+1):
        if sp[p] == p:
            for i in range(p*p,n+1,p):
                if sp[i] == i:
                    sp[i] = p
    return sp


def factors(a, sp):
    out = []
    while a > 1:
        out.append(sp[a])
        a //= sp[a]
    return out


def band(q, n):
    if q**6 <= n:
        return -1
    j = 0
    while (q << (j+1))**3 <= n:
        j += 1
    assert (q << j)**3 <= n < (q << (j+1))**3
    return j


def label(a, n, sp):
    big, small = [1,1], []
    for p in factors(a,sp):
        if p**3 > n:
            big.append(p)
        else:
            small.append(p)
    assert len(big) <= 4
    x,y = big[-1],big[-2]
    assert x*y*prod(small)==a and y*y <= n
    count = 0
    for q in small:
        j = band(q,n)
        if j < 0:
            continue
        count += 1
        assert y==1 or x**3 <= (n << (3*(j+1)))
    assert count <= 5
    return (0,x), (1,y), small


def core(a, labels):
    a = set(a)
    while a:
        deg = Counter(v for i in a for v in labels[i][:2])
        b = {i for i in a if min(deg[v] for v in labels[i][:2]) >= 2}
        if b == a:
            return sorted(a), deg
        a = b
    return [], Counter()


def recordtest(a, n, labels, sp):
    a, deg = core(a, labels)
    if not a:
        return 0
    m = len(a)
    d = m-len(deg)
    assert d >= 0
    by_degree = {}
    groups = defaultdict(list)
    record_sets = defaultdict(set)
    allq = [q for q in range(2,n+1) if sp[q] == q and q**3 <= n]
    buckets = defaultdict(list)
    for q in allq:
        buckets[band(q,n)].append(q)
    limits = {}
    for j,qs in buckets.items():
        if j >= 0:
            small = [v for v in deg if v[1]**3 <= n << (3*(j+1))]
            contacts = {i for i in a if any(q in qs for q in labels[i][2])}
            assert len(contacts) <= sum(deg[v] for v in small) <= 2*len(small)+2*d
            limits[j] = 5*(2*len(small)+2*d)
    for mask in range(1 << m):
        data = [i for k,i in enumerate(a) if mask >> k & 1]
        sel = Counter(v for i in data for v in labels[i][:2])
        indeg = tuple((deg[v]-sel[v]) if not v[0] else sel[v] for v in deg)
        facts = Counter(p for i in data for p in factors(i,sp))
        large = tuple(sorted((p,k) for p,k in facts.items() if p**3>n))
        assert by_degree.setdefault(indeg, (len(data),large)) == (len(data),large)
        for j,qs in buckets.items():
            if j >= 0:
                item = tuple(facts[q] for q in qs)
                assert sum(item) <= limits[j]
                record_sets[j].add(item)
        key = indeg, tuple(facts[q] for q in allq)
        groups[key].append(mask)
    for j, items in record_sets.items():
        s = len(buckets[j])
        assert len(items) <= comb(limits[j]+s, s)
    large_groups = 0
    for masks in groups.values():
        if len(masks) <= m+1:
            continue
        large_groups += 1
        for u, v in combinations(masks,2):
            if (u & ~v).bit_count() % 2 == 0:
                s = {i for k,i in enumerate(a) if (u & ~v) >> k & 1}
                t = {i for k,i in enumerate(a) if (v & ~u) >> k & 1}
                assert s.isdisjoint(t) and len(s)==len(t)>0 and prod(s)==prod(t)
                break
        else:
            raise AssertionError("Gram assertion failed")
    # Every integer excess down to zero is reached by one-edge deletion.
    reachable = {d}
    while a:
        a, deg = core(a[1:], labels)
        assert d-1 <= len(a)-len(deg) <= d
        d = len(a)-len(deg)
        reachable.add(d)
    assert reachable == set(range(max(reachable)+1))
    return large_groups


def lower_test():
    for v in (1,3):
        rows = [(2,1,0),(2,0,1),(2,0,0),(0,1,1),(v,0,0),(0,3,0),(0,0,3)]
        sums = {tuple(sum(x[j] for i,x in enumerate(rows) if mask>>i&1)
                      for j in range(3)) for mask in range(128)}
        assert len(sums)==128
    print("seven-label gadgets: both injective on all 128 subsets")


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    orientation_test()
    sp = sieve(125000)
    rng = Random(795)
    trials = hits = 0
    for n in (63,64,65,124,125,126,729,4096,15625,125000):
        vals = {a:label(a,n,sp) for a in range(1,n+1)}
        if n <= 4096:
            for _ in range(7):
                a = rng.sample(range(1,min(n,120)+1),12)
                hits += recordtest(a,n,vals,sp)
                trials += 1
        if n >= 4096:
            hits += recordtest(range(1,15),n,vals,sp)
            trials += 1
        del vals
    print("label checks:",sum((63,64,65,124,125,126,729,4096,15625,125000)))
    print("subset tests:",trials,"record fibers larger than m+1:",hits)
    lower_test()
    print("PASS")


if __name__ == "__main__":
    main()
