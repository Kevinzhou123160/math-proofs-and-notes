"""Finite consistency check for Lemma 2. Python 3.10+, standard library only.

Each operation takes place in the fixed table of integers 1 through 5000.
The paper's proof is independent of this check.
"""
from collections import Counter
from functools import lru_cache
from math import prod
from random import Random

LIMIT = 5000


def make_table():
    factors = [{} for _ in range(LIMIT + 1)]
    for p in range(2, LIMIT + 1):
        if factors[p]:
            continue
        power = p
        while power <= LIMIT:
            for i in range(power, LIMIT + 1, power):
                factors[i][p] = factors[i].get(p, 0) + 1
            power *= p
    return factors


factors = make_table()


def check(kind, seed, samples):
    random = Random(seed)
    at_power = {}
    for v in range(2, LIMIT + 1):
        if len(factors[v]) != 1:
            continue
        if kind == "unitary":
            at_power[v] = v - 1
        elif kind == "random":
            at_power[v] = random.randrange(1, v) if v % 2 == 0 else random.randrange(2, v, 2)
        else:
            raise ValueError(kind)
    values = [0] + [prod(at_power[p**a] for p, a in factors[n].items())
                   for n in range(1, LIMIT + 1)]
    assert all(1 <= values[n] < n for n in range(2, LIMIT + 1))
    totals = Counter()

    @lru_cache(maxsize=None)
    def edges(v):
        return factors[at_power[v]]

    # This decoder receives only the record, Y and the function.
    def recover(base, exponent, length, deletions, increases, y):
        current = {base: exponent}
        position = 0
        for _ in range(length):
            candidate = prod(at_power[p**a] for p, a in current.items())
            current = {}
            for q, a in sorted(factors[candidate].items()):
                if q > y:
                    if not deletions[position]:
                        current[q] = a + increases[position]
                    position += 1
        assert not any(deletions[position:]) and not any(increases[position:])
        return current

    def one(n, y):
        B = (n - 1).bit_length()
        K = 0
        while y ** (K + 1) <= n:
            K += 1
        trajectory = [n]
        while trajectory[-1] > 1:
            trajectory.append(values[trajectory[-1]])
        rows = [factors[v] for v in trajectory]
        marked = [{p for p in rows[0] if p > y}]
        pred = [{}]
        for row, nxt in zip(rows, rows[1:]):
            all_pred = {q: {p for p, a in row.items() if q in edges(p**a)}
                        for q in nxt if q > y}
            marked.append({q for q, ps in all_pred.items() if any(p <= y for p in ps)})
            pred.append({q: {p for p in ps if p > y} for q, ps in all_pred.items()})
        totals["trajectories_with_cutoff"] += 1
        for t, row in enumerate(rows):
            for z in row:
                if z <= y:
                    continue
                ancestors = {t: {z}}
                s = t
                while not (ancestors[s] & marked[s]):
                    ancestors[s-1] = set().union(*(pred[s][q] for q in ancestors[s]))
                    s -= 1
                assert sum(len(ancestors[j]) for j in range(s, t)) <= B
                for r in ancestors[s] & marked[s]:
                    D = {r}
                    deletes, increments = [], []
                    total_e = 0
                    for j in range(s, t):
                        A, A1 = ancestors[j], ancestors[j+1]
                        U = A - D
                        D1 = {q for q in A1 if pred[j+1][q] & D}
                        U1 = A1 - D1
                        e = sum(1 for p in A for q in edges(p**rows[j][p])
                                if q > y and q not in A1)
                        total_e += e
                        def M(i, S):
                            return prod(p**rows[i][p] for p in S)
                        assert M(j+1, A1) * y**e * 2**len(A) <= M(j, A)
                        term = prod(at_power[p**rows[j][p]] for p in D)
                        corrections = 0
                        for q, a in sorted(factors[term].items()):
                            if q <= y:
                                continue
                            deletes.append(int(q not in D1))
                            increase = rows[j+1][q] - a if q in D1 else 0
                            assert increase >= 0
                            increments.append(increase)
                            corrections += increase
                        assert M(j+1, U1) * y**corrections <= M(j, U)
                        D = D1
                    assert sum(deletes) <= total_e <= K
                    assert sum(increments) <= K
                    assert len(deletes) == len(increments) <= B+K
                    padding = [0] * (B + K - len(deletes))
                    result = recover(r, rows[s][r], t-s, deletes+padding, increments+padding, y)
                    assert result == {z: rows[t][z]}
                    totals["recovered"] += 1
                    totals["nonempty_deletion"] += int(any(deletes))
                    totals["nonempty_correction"] += int(any(increments))
                    totals["both"] += int(any(deletes) and any(increments))
                    totals["max_length"] = max(totals["max_length"], t-s)
                    if kind == "unitary" and (n, y, t, z) == (736, 2, 2, 5):
                        assert (r, s, deletes, increments) == (31, 1, [1, 0], [0, 1])
                        totals["worked_example"] += 1

    for n in samples:
        for y in (2, 3, 5, 11):
            if y <= n:
                one(n, y)
    print(kind, seed, dict(sorted(totals.items())))
    if kind == "unitary":
        assert totals["worked_example"] == 1 and totals["both"] >= 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are checked.")
    fixed = list(range(2, 501)) + [736] + list(range(800, LIMIT+1, 17))
    check("unitary", 0, fixed)
    for seed in (1, 17, 158):
        check("random", seed, fixed)
    print("All finite checks passed.")
