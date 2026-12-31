"""Exact checks of all finite inequalities used in Shapiro.md and Upper.md.

Run with Python 3.9+ in normal mode. Uses only the standard library.
These are checks of constants, not a formal verification of the proofs.
"""
from fractions import Fraction as Q
from math import factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Run without -O, so that each assertion is checked.")


def height(n):
    k = 0
    while n != 1:
        n = sum(gcd(j, n) == 1 for j in range(1, n + 1))
        k += 1
    return k


def F(n):
    return height(n) - int(n > 1 and n % 2 == 1)


def w(n):
    return Q(n**5, 400**F(n))


primes = [p for p in range(2, 21) if all(p % q for q in range(2, p))]
assert primes == [2, 3, 5, 7, 11, 13, 17, 19]
assert [F(p) for p in primes] == [1, 1, 2, 2, 3, 3, 4, 3]
assert all(0 < w(p) < 1 for p in primes)
assert 1 / ((1 - w(2)) * (1 - w(3))) == Q(10000, 3611) < Q(14, 5)
bounds = [20, 106, 3, 6, 1, 39]
assert all(w(p) < Q(c, 1000) for p, c in zip(primes[2:], bounds))
assert Q(sum(bounds), 1000) < Q(1, 5)
assert prod(1 / (1 - w(p)) for p in primes) < Q(7, 2)
assert sum(w(i) for i in (1, 2, 3, 9)) == Q(329049, 160000) > 2
assert Q(2, 25) * Q(21, 20)**5 < Q(5, 48)
assert Q(7, 2) + 6 * Q(5, 48) * (6 - 2) == 6
assert sum(Q(3**i, factorial(i)) for i in range(9)) == Q(89641, 4480) > 20
print("Shapiro.md: all finite checks passed")

z = 17 * 2**31
t = Q(z, 2**36)
K = Q(7, 6)
assert z > 2**35
assert t == Q(17, 32)
v3 = t * Q(2, 3)**36
assert v3 + t**2 * Q(4, 5)**36 < Q(1, 1000)
assert t**4 * Q(16, 17)**36 < Q(9, 1000)
assert t**8 / (1 - t**8) < Q(13, 2000)
assert Q(1, 1000) + Q(9, 1000) + Q(13, 2000) == Q(33, 2000)
assert t / (1 - t) * v3 * K < Q(1, 1000)
assert t / (1 - t**2) < Q(3, 4)
assert Q(3, 4) * (K - 1) == Q(1, 8)
assert Q(33, 2000) + Q(1, 1000) + Q(1, 8) == Q(57, 400) < Q(1, 7)
assert 1 + K / 7 == K
assert K / (1 - t) == Q(112, 45)
print("Upper.md: all finite checks passed")

# The main manuscript uses the first ten exponents and a plain geometric tail.
exponents = [k for k in range(1, 11) if all((2**k + 1) % j for j in range(2, 2**k + 1))]
assert exponents == [1, 2, 4, 8]
assert sum(Q(z**k, (2**k + 1)**36) for k in exponents) <= Q(147, 10000)
assert t**11 / (1 - t) < Q(23, 10000)
assert v3 < Q(1, 10**6)
assert t / (1 - t) < 2
assert 2 * v3 * K < Q(1, 2000)
assert Q(17, 1000) + Q(1, 2000) + Q(1, 8) == Q(57, 400) < Q(1, 7)
print("Main article, Lemma 3: all finite checks passed")
