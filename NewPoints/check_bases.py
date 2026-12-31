"""Check the matroid and support averages in OpenCurves.md.

Use exact integer minors and a merely transitive cyclic group. The examples
include non-invariant families of bases. No external packages are needed.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def full_minor(mat, subset):
    """Fraction-free elimination for an integer maximal minor."""
    n = len(mat)
    a = [[row[j] for j in subset] for row in mat]
    prev = 1
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return False
        a[j], a[k] = a[k], a[j]
        for i in range(j+1, n):
            for l in range(j+1, n):
                v = a[i][l]*a[j][j] - a[i][j]*a[j][l]
                assert v % prev == 0
                a[i][l] = v // prev
        prev = a[j][j]
    return True


def examples(d, t, r):
    k = d+1-t
    # Coordinates up to independent nonzero scaling are evaluations at the
    # roots of polynomials of degree at most d-t = k-1.
    points = [(-1)**i*(1+i//2) for i in range(d)]
    yield [[x**j for x in points] for j in range(r)]
    if r < k:
        def common(x):
            return prod(x-y for y in points[:k-r])
        yield [[common(x)*x**j for x in points] for j in range(r)]
    if 1 < r and 2*r <= k+1:
        yield [[x**(2*j) for x in points] for j in range(r)]
    if 1 < r < k:
        yield [[x**j + (j+1)*x**(k-1) for x in points] for j in range(r)]


def check(d, t, r, mat):
    full = (1 << d)-1
    dual = [full ^ sum(1 << i for i in tup)
            for tup in combinations(range(d), r) if full_minor(mat, tup)]
    assert dual
    for i in range(d):
        subset = [b for b in dual if b & (1 << i)]
        for j in range(d):
            if i == j:
                continue
            count = sum(1 for b in subset if b & (1 << j))
            assert (r+t-2)*count >= (t-2)*len(subset)

    # Rotate the dual basis by all elements of C_d. A zeta transform counts
    # how often gB contains S, equivalent to gI having empty intersection.
    cnt = [0]*(1 << d)
    for b in dual:
        for j in range(d):
            cnt[((b << j) & full) | (b >> (d-j))] += 1
    for j in range(d):
        bit = 1 << j
        for mask in range(1 << d):
            if not mask & bit:
                cnt[mask] += cnt[mask | bit]
    assert cnt[0] == d*len(dual)
    gam = Q(1, 2) * (1-Q((d-r)*(t-2), d*(r+t-2)))
    for mask in range(1 << d):
        s = mask.bit_count()
        if s < 2:
            continue
        cost = Q(cnt[0]-cnt[mask], s*cnt[0])
        assert cost <= gam
        if r == d+1-t and s == 2:
            assert cost == gam
    return int(len(dual) < comb(d, r)), (1 << d)-1-d


def check_proper(d, k):
    """Check the extra saving for proper transitive groups at full rank."""
    ell = d-k
    H = Q(k*(k-1), 2*d*(d-1))
    gam = Q(k, d)-H
    eps = Q(1, 8*d*(d-1)**2)
    uniform = lambda s: (1-Q(comb(d-s, k), comb(d, k)))/s
    assert uniform(2) == gam
    assert gam-uniform(3) == H*(1-Q(2*(k-2), 3*(d-2)))
    for s in range(3, d+1):
        assert (7*uniform(s)+Q(k, d))/8 <= gam-H/6 <= gam-eps
    shapes = 0
    for a in range(2, d):
        if d % a:
            continue
        # d/a equal complete blocks. Concentrate the ell vertices
        # in full blocks and at most one partially occupied block.
        nblocks, extra = divmod(ell, a)
        edges = d*(a-1)//2
        emax = nblocks*comb(a, 2)+comb(extra, 2)
        mean = Q(comb(ell, 2)*(a-1), d-1)
        assert emax-mean >= Q(1, d-1)
        mixed = (7*gam + (1-Q(emax, edges))/2)/8
        assert gam-mixed >= eps
        shapes += 1
    return shapes


if __name__ == "__main__":
    count = non_uniform = supports = 0
    for d in range(3, 11):
        for t in range(3, d+1):
            for r in range(1, d+2-t):
                for mat in examples(d, t, r):
                    nu, cases = check(d, t, r, mat)
                    count += 1
                    non_uniform += nu
                    supports += cases
    exp_checks = shapes = 0
    for d in range(3, 81):
        for t in range(3, d+1):
            k = d+1-t
            if k >= 2:
                shapes += check_proper(d, k)
            for r in range(1, k+1):
                gam = Q(1, 2)*(1-Q((d-r)*(t-2), d*(r+t-2)))
                gap = Q(k, 2*(d-1)) - gam + Q(r*(t-2), 2*d*(d-1))
                assert gap == Q((d-r)*(t-2)*(k-r), 2*d*(r+t-2)*(d-1))
                assert (gap == 0) == (r == k)
                if r < k:
                    assert gap >= Q(1, 8*d*(d-1)**2)
                exp_checks += 1
    print(f"{count} rational matrices, including {non_uniform} nonuniform matroids")
    print(f"{supports} support tests under C_d, 3 <= d <= 10")
    print(f"{exp_checks} exact exponent checks through d = 80")
    print(f"{shapes} proper transposition-graph checks through d = 80")
