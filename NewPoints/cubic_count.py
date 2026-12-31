"""Exact height counts from CubicHeights.md. Python 3.10+.

    python cubic_count.py 14             # ordinary absolute height H
    python cubic_count.py --cube 2392    # T = H^3
    python cubic_count.py --check        # independent polynomial enumeration

Uses rational arithmetic. The enumeration uses the cited classification
of which cubic fields coincide. It tests the cutoffs and orbit counts.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt

CLASSES = ((-1, 5, 12, 1259), (0, 3, 54), (1, 66), (2, 2389))
REPEAT = {a: g[0] for g in CLASSES for a in g[1:]}


def counts(t):
    """Return (non-Galois, cyclic) for T = H^3."""
    t = Fraction(t)
    if t <= 1:
        return 0, 0
    a = (t**3-t**2+1) // (t**2+t)
    c = (t**3-3*t**2+1) // (t**2-t)
    return (int(t**3-t-1 >= 0) + int(t**3-t**2-1 >= 0) + max(a-1, 0),
            max(c+2, 0) - sum(r <= c for r in REPEAT))


# A triple (a,b,c) stands for Z^3 + a Z^2 + b Z + c.
def inverse(f):
    a,b,c = f
    return b*c, a*c, c


def complement(f):
    a,b,c = f
    return -3-a, 3+2*a+b, -1-a-b-c


def orbit(f):
    result, stack = set(), [f]
    while stack:
        q = stack.pop()
        if q not in result:
            result.add(q)
            stack.extend((inverse(q), complement(q)))
    return result


def discriminant(f):
    a,b,c = f
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def small_measure(f, t):
    # A monic cubic unit has measure equal to the largest absolute
    # value of a root or its inverse. In the nonreal case it is enough
    # to test the one real root and its inverse, by the norm identity.
    h, k = t.numerator, t.denominator
    three = discriminant(f) > 0
    for a,b,c in (f, inverse(f)):
        for sign in (1,-1):
            # Coefficients of sign * f(sign*(X+t)), cleared by k^i.
            if h**3 + sign*a*h*h*k + b*h*k*k + sign*c*k**3 < 0:
                return False
            if three:
                # All roots real. All are <= 0 after the shift iff the
                # polynomial has nonnegative coefficients.
                if 3*h*h + 2*sign*a*h*k + b*k*k < 0 or 3*h+sign*a*k < 0:
                    return False
    return True


def key(f):
    o = orbit(f)
    def reps(s,t):
        return [a for a,b,c in o if c == s and 1+a+b+c == t]
    if reps(1,-1):
        a = max(reps(1,-1))
        assert a >= -1 and len(o) == 2
        assert discriminant(f) == (a*a+3*a+9)**2
        return True, REPEAT.get(a,a)
    a = max(reps(-1,-1))
    assert a >= -2 and len(o) == 6
    d = discriminant(f)
    assert d == (a*a+5*a+3)**2 - 32
    assert (d >= 0 and isqrt(d)**2 == d) == (a == 1)
    if a == 1:
        return True,-1
    return False, (0 if a == -2 else a)


def enumerate_forms(t):
    t = Fraction(t)
    if t < 1:
        return 0,0
    # Each coefficient of a monic cubic is at most 3 times its measure
    # in absolute value, by the elementary symmetric polynomials.
    bound = int(3*t)
    fields = set()
    for a in range(-bound, bound+1):
        for c in (-1,1):
            for e in (-1,1):
                f = (a, e-1-c-a, c)
                if small_measure(f,t):
                    fields.add(key(f))
    cyclic = sum(int(x) for x,_ in fields)
    return len(fields)-cyclic,cyclic


def check():
    samples = {Fraction(i,20) for i in range(20,121)}
    samples.update(Fraction(i) for i in range(7,41))
    for a in REPEAT:
        samples.update((Fraction(a+2), Fraction(a+3)))
    for t in sorted(samples):
        x,y = counts(t),enumerate_forms(t)
        assert x == y, (t,x,y)
    for t in range(3,10001):
        assert counts(t) == (t-1,t-1-sum(a <= t-3 for a in REPEAT))
    assert sum(counts(13**3)) == 2*13**3-8
    assert sum(counts(14**3)) == 2*14**3-9
    print("Verified", len(samples), "enumerated cutoffs and 9998 integer identities.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", nargs="?", type=Fraction)
    parser.add_argument("--cube", action="store_true", help="read T=H^3 directly")
    parser.add_argument("--check", action="store_true", help="enumerate monic cubics")
    arg = parser.parse_args()
    if arg.check:
        check()
    if arg.cutoff is not None:
        t = arg.cutoff if arg.cube else arg.cutoff**3
        a,b = counts(t)
        print("T =", t, "non-Galois =",a,"cyclic =",b,"total =", a+b)
    elif not arg.check:
        parser.print_help()
