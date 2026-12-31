"""Exact small-degree cross-checks for Projective.md, independent of (V)."""

from fractions import Fraction as Q
from math import comb, lcm


def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(cap, n), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def check_sd(d):
    beta = Q(0)
    b = [Q(0)] * (d+1)
    types = 0
    for p in partitions(d, d):
        order = lcm(*p)
        if order == 1:
            continue
        types += 1
        ind = d - len(p)
        beta = max(beta, Q(order-1, order*ind))
        # Group powers sigma^j by the number of fixed letters.
        hist = {}
        for j in range(order):
            f = sum(i for i in p if j % i == 0)
            hist[f] = hist.get(f, 0)+1
        assert order*ind == sum((d-f)*h for f, h in hist.items())
        for r in range(1, d+1):
            total = comb(d, r)
            # An ordered tuple is fixed iff all its letters are fixed.
            # The common r! cancels in the ratio.
            fixed = sum(comb(f, r)*h for f, h in hist.items())
            ratio = Q(order*total-fixed, order*total*ind)
            b[r] = max(b[r], ratio)
    assert beta == Q(1, 2)
    for r in range(1, d+1):
        assert b[r] == Q(r*(2*d-r-1), 2*d*(d-1))
    for g in range(2, max(20, (d-1)**2+3)):
        kappa = Q(g-1, d*(g+d-1))
        exps = [b[r]-r*kappa for r in range(1, d+1)]
        assert max(exps) <= Q(d, 2*(g+d-1))
        assert (max(exps) == exps[0]) == (g >= (d-1)**2)
        if d >= 2*g+2:
            lower = Q(d-g+1, 2*(g+d-1))
            assert lower <= max(exps[:d-g])
    return types


if __name__ == "__main__":
    count = sum(check_sd(d) for d in range(2, 19))
    print(f"Verified S_d for d=2,...,18 over {count} nonidentity cycle types.")
