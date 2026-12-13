"""Small rational matrices. Reject inexact inputs at certificate boundaries."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def square(a, n):
    require(n > 0 and len(a) == n and all(len(row) == n for row in a)
            and all(type(x) in (int, Q) for row in a for x in row),
            "expected an exact square matrix")


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def transpose(a):
    return tuple(zip(*a, strict=True))


def mul(a, b):
    columns = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in columns) for row in a)


def outer(v):
    return mul(transpose((v,)), (v,))


def add(a, b, scale=1):
    return tuple(tuple(x + scale*y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def det(a):
    """Bareiss elimination with row pivoting after clearing denominators."""
    n = len(a)
    square(a, n)
    d = lcm(*(x.denominator for row in a for x in row))
    b = [[int(x*d) for x in row] for row in a]
    previous = sign = 1
    for k in range(n-1):
        if not b[k][k]:
            pivot = next((i for i in range(k+1, n) if b[i][k]), None)
            if pivot is None:
                return Q(0)
            b[k], b[pivot] = b[pivot], b[k]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                b[i][j], rem = divmod(b[k][k]*b[i][j] - b[i][k]*b[k][j], previous)
                require(rem == 0, "Bareiss division")
        previous = b[k][k]
    return Q(sign*b[-1][-1], d**n)


def minors(a, leading=False):
    """Principal minors grouped by order, in lexicographic index order."""
    n = len(a)
    square(a, n)
    for size in range(1, n+1):
        for ids in combinations(range(n), size):
            yield det(tuple(tuple(a[i][j] for j in ids) for i in ids))
            if leading:
                break


def psd(a):
    square(a, len(a))
    require(tuple(map(tuple, a)) == transpose(a), "asymmetric matrix")
    require(min(minors(a)) >= 0, "negative principal minor")


def rejects(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise RuntimeError(f"{check.__name__} accepted a negative control")
