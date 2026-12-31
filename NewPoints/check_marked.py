"""Finite checks for the cubic thresholds and the quartic residue condition."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def multiply(a, b):
    return tuple(sum(a[2*i+h]*b[2*h+j] for h in range(2))
                 for i in range(2) for j in range(2))


def matrices():
    identity = (1, 0, 0, 1)
    swap = (0, 1, 1, 0)
    complement = (-1, 1, 0, 1)
    out = []
    for first in [identity, complement, multiply(swap, complement)]:
        for last in [identity, swap]:
            out.append(multiply(first, last))
    return out


def test_kind(matrix):
    a, b, c, d = matrix
    assert abs(a*d-b*c) == 1
    return tuple(sorted([(abs(a), abs(c)), (abs(b), abs(d))]))


def target(matrix):
    a, b, c, d = matrix
    return (2*a+b)*pow(2*c+d, -1, 5) % 5


def quartic():
    matrices_ = matrices()
    assert Counter(target(m) for m in matrices_) == {2: 2, 3: 2, 4: 2}
    assert sorted(Counter(test_kind(m) for m in matrices_).values()) == [2,2,2]
    total = Q()
    for e0, e1 in product((-1, 1), repeat=2):
        stats = Counter()
        for a, b in product(range(5), repeat=2):
            def F(z):
                return z**4 + e0 + (e1-1-e0)*z + z*(z-1)*(a*z+b)
            assert (F(0), F(1)) == (e0, e1)
            zeros = {i for i in (2,3,4) if F(i) % 5 == 0}
            assert len(zeros) < 3
            if 2 in zeros:
                continue
            selected = [m for m in matrices_ if target(m) not in zeros]
            count = len({test_kind(m) for m in selected})
            assert count in [2,3]
            volume = 3+count
            stats[(len(zeros), len(selected), volume)] += 1
            total += Q(volume, 25*len(selected))
        assert stats == {(0,6,6): 13, (1,4,6): 6, (2,2,5): 1}
    assert total == Q(98,25)
    print("Quartic model, 4 signs x 25 residues:", total)


def cubic():
    repeats = (3,5,12,54,66,1259,2389)
    for T in range(3,10001):
        A = (T**3-3*T**2+1)//(T**2-T)
        B = (T**3-T**2+1)//(T**2+T)
        assert A == T-3 and B == T-2
        assert T**3-(A+3)*T**2+A*T+1 >= 0
        assert T**3-(A+4)*T**2+(A+1)*T+1 < 0
        assert T**3-(B+1)*T**2-B*T+1 >= 0
        assert T**3-(B+2)*T**2-(B+1)*T+1 < 0
        E = A+B+3-sum(m <= A for m in repeats)
        assert (E == 2*T-9) == (T >= 2392)
        if T in (13**3,14**3):
            print(f"Cubic model, T={T}, E={E}, 2T-E={2*T-E}")


if __name__ == "__main__":
    cubic()
    quartic()
