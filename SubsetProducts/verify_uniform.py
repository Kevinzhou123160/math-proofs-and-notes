"""Finite consistency checks for PrimeProducts.md. Python 3, standard library only.
These checks do not replace the asymptotic arguments in the manuscript.
"""

from fractions import Fraction
from math import comb


def subset_count(primes, patterns):
    labels = []
    for pattern in patterns:
        val = 1
        for i in pattern:
            val *= primes[int(i)]
        labels.append(val)
    products = {1}
    for v in labels:
        additional = {u * v for u in products}
        assert products.isdisjoint(additional)
        products.update(additional)
    assert len(products) == 2 ** len(patterns)
    return len(products)


def compare_gram():
    checks = 0
    for p, end in [(2, 9), (3, 6), (5, 4), (7, 4), (11, 3)]:
        for h in range(1, end):
            q = p ** h
            for t in range(3 * q + 2):
                assert comb(t + q - 1, q - 1) % p == int(t % q == 0)
                checks += 1
    return checks


def test_crossings():
    c = -1 - Fraction(3, 4) - Fraction(14, 15) + Fraction(117, 128) + Fraction(16, 9)
    d = 1 - Fraction(27, 128) - Fraction(64, 81)
    assert c == Fraction(49, 5760)
    assert d == -Fraction(11, 10368)
    assert c + 3 * d == Fraction(23, 4320)
    assert Fraction(3, 10) / 8 + Fraction(7, 10) / 6 == Fraction(37, 240)
    for degree in range(1, 1001):
        assert degree * min(2, degree - 1) <= 3 * (degree - 1)
        assert Fraction(1, degree + 1) >= Fraction(4 - degree, 6)
        if degree >= 2:
            b = Fraction(comb(degree, degree // 2) ** 2, 2 ** degree)
            assert b >= Fraction(9, 8) ** (degree - 2)


def test_triangles(length):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    triples = []
    for i in range(length):
        a, b, c = primes[3 * i:3 * i + 3]
        triples.extend([a * b, a * c, b * c])
        if i > 0:
            triples.append(primes[3 * i - 1] * b)
    products = {1}
    for v in triples:
        more = {a * v for a in products}
        assert products.isdisjoint(more)
        products.update(more)
    assert len(products) == 2 ** (4 * length - 1)
    return len(products)


if __name__ == '__main__':
    primes = (2, 3, 5, 7, 11, 13, 17)
    original = ('001', '002', '00', '12', '000', '111', '222')
    improved = ('001', '002', '00', '12', '0', '111', '222')
    squarefree = ('24', '0', '456', '2', '035', '236', '05', '134',
                  '346', '125', '016')
    assert all(len(x) == len(set(x)) for x in squarefree)
    assert all(len(set(x) & set('024')) == 1 for x in squarefree if len(x) == 3)
    large = ('123', '025', '057', '147', '045', '047', '046',
             '245', '267', '35', '3', '012', '156')
    assert all(len(x) == len(set(x)) for x in large)
    assert all(set(x) & set('012') for x in large if len(x) == 3)
    assert all(not {'3','4'} <= set(x) for x in large if len(x) == 3)
    assert all(x == '123' for x in large if len(x) == 3 and '3' in x)
    weights = (-1,2,-1,-1,-1,2,2,-1)
    assert [sum(weights[int(i)] for i in x) for x in large] == [
        0,0,0,0,0,-3,0,0,0,1,-1,0,6]
    assert 9*Fraction(1171,1296)**2 > Fraction(583,300)**3
    assert Fraction(77,300)+Fraction(23,600) == Fraction(59,200)
    print('Squarefree thirteen labels, products', subset_count(primes+(19,),large))
    print('Original seven labels, products', subset_count(primes, original))
    print('Modified seven labels, products', subset_count(primes, improved))
    print('Squarefree eleven labels, products', subset_count(primes, squarefree))
    print('Four triangles, products', test_triangles(4))
    print('Prime-power coefficient checks', compare_gram())
    test_crossings()
    print('Degree checks through 1000, exact matching inequalities passed')
