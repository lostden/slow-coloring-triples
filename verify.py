"""Independent game computations for the paper. Python 3.10+, standard library."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb


def tri(q):
    return q * (q + 1) // 2


def correction(d, z):
    b, r = divmod(z, 3)
    if d < b:
        return 0
    k, e = divmod(d - b, 2)
    if e:
        return k * z + (3 * b if r == 0 else 2 * b + 1)
    return k * z + (0 if r == 2 else b)


def counters(parts):
    x = sum(1 if i == 1 else i // 2 - 1 for i in parts)
    y = sum(i % 2 == 0 for i in parts)
    z = sum(i > 1 and i % 2 == 1 for i in parts)
    return x, y, z


def upper(parts):
    x, y, z = counters(parts)
    return tri(x + y + 2 * z) + tri(y) + correction(y - x, z)


special = {(5, 2), (8, 3), (11, 4), (14, 5), (6, 3), (9, 4), (10, 5)}


def cap(n, h):
    q, e = divmod(n + h, 2)
    return tri(q) + e + int((n, h) in special)


def partitions(n, m=1):
    if n == 0:
        yield ()
    for i in range(m, n + 1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def reduce_one(parts, i, r):
    left = list(parts)
    left.remove(i)
    if i > r:
        left.append(i - r)
    return tuple(sorted(left))


@cache
def score(parts):
    """Direct minimax by a threshold on the post-move score.

    For every possible minimum child score u, select in each part the
    largest mark with child score at least u, or zero. A reply lies in
    one part and may optimally exhaust its marks by monotonicity.
    """
    if not parts:
        return 0
    counts = Counter(parts)
    table = {
        i: [score(reduce_one(parts, i, j)) for j in range(1, i + 1)]
        for i in counts
    }
    best = 0
    for u in set().union(*table.values()):
        total = 0
        for i, row in table.items():
            total += counts[i] * max((j for j, v in enumerate(row, 1) if v >= u), default=0)
        if total:
            best = max(best, total + u)
    return best


@cache
def direct(parts):
    """Try every nonzero mark vector and every legal reply size."""
    if not parts:
        return 0
    value = 0
    for marks in product(*(range(i + 1) for i in parts)):
        if any(marks):
            value = max(value, sum(marks) + min(
                direct(reduce_one(parts, i, t))
                for i, r in zip(parts, marks) for t in range(1, r + 1)
            ))
    return value


def main():
    maxima = {}
    checks = little = dense = 0
    for n in range(1, 31):
        for parts in partitions(n):
            h = len(parts)
            s = score(parts)
            assert s <= upper(parts) <= cap(n, h), (parts, s)
            checks += 1
            if n <= 10:
                assert direct(parts) == s
                little += 1
            maxima[n, h] = max(maxima.get((n, h), 0), s)
    for (n, h), s in maxima.items():
        if n <= 3 * h:
            assert s == cap(n, h), (n, h, s)
            dense += 1
    count = 0
    for h in range(1, 41):
        for x in range(h + 1):
            for y in range(h - x + 1):
                z = h - x - y
                parts = (1,) * x + (2,) * y + (3,) * z
                assert score(parts) == upper(parts), parts
                count += 1
    assert count == comb(43, 3) - 1
    print(checks, "nonempty integer partitions through order 30")
    print(little, "cross-checks by unrestricted minimax through order 10")
    print(dense, "maxima for h <= n <= 3h through order 30")
    print(count, "exact small-part profiles through 40 parts")
    print("Seven exceptions", sorted(special))


if __name__ == "__main__":
    main()
