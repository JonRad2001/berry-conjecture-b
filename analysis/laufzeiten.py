"""Exact finite checks of HochLinear §§1, 4 and 7, HochWege §5.

Run with python -B laufzeiten.py. Uses only Python's standard library. No asymptotic estimate is tested.
"""
from fractions import Fraction as Q
from functools import lru_cache, cache
from itertools import product


def mean(U):
    a, b = U
    return a / (a + b)


def children(U):
    a, b = U
    return (a + 1, b), (a, b + 1)


def expectation(U, func):
    plus, minus = children(U)
    x = mean(U)
    return x * func(plus) + (1 - x) * func(minus)


def first(n, U, V):
    """Bellman value of a specified first pull with n+1 observations."""
    return mean(U) + expectation(U, lambda A: value(n, A, V))


@cache
def value(n, U, V):
    """Bellman value with n observations."""
    return max(first(n - 1, U, V), first(n - 1, V, U)) if n else Q(0)


def run(A, n):
    a, b = A
    survival = Q(1)
    terms = []
    for k in range(n):
        prob = survival * b / (a + b + k)
        terms.append((k + 1, (a + k, b + 1), prob))
        survival -= prob
    return survival, terms


def sign(x):
    return int(x > 0) - int(x < 0)


@lru_cache(None)
def run_gap(A, B, n):
    sa, terms_a = run(A, n)
    sb, terms_b = run(B, n)
    return (sa - sb
            + sum(prob * max(0, run_gap(C, B, n - k))
                  for k, C, prob in terms_a)
            + sum(prob * min(0, run_gap(A, C, n - k))
                  for k, C, prob in terms_b))


def forced(A, B, n):
    """Reward when the first run on A is prescribed, then play optimally."""
    sa, terms = run(A, n)
    return n * sa + sum(prob * (k - 1 + value(n - k, C, B))
                        for k, C, prob in terms)


def affine(A, B, n):
    """F+ in (9), in original, unscaled units."""
    a, b = B
    survival = Q(1)
    result = Q(0)
    for k in range(n):
        result += survival * (mean(A) - mean((a+k, b)))
        survival *= (a + k) / (a + b + k)
    return result


def beta_check(A, B, n):
    g = run_gap(A, B, n)
    assert abs(g) <= 1
    assert g == forced(A, B, n) - forced(B, A, n)
    assert sign(g) == sign(first(n - 1, A, B) - first(n - 1, B, A))
    sa, terms_a = run(A, n)
    sb, terms_b = run(B, n)
    assert affine(A, B, n) == sa - sb + sum(
        prob * affine(C, B, n - k) for k, C, prob in terms_a)
    assert -affine(B, A, n) == sa - sb - sum(
        prob * affine(C, A, n - k) for k, C, prob in terms_b)
    run_gap.cache_clear()
    value.cache_clear()


def reverse_and_cycles(n, denom, num):
    """Raw units with q=num/denom, omitting the common positive multiplier."""
    nreverse = ncycles = 0
    for word in product((0, 1), repeat=n):
        if word[-1]:
            for d in range(1, n):
                if word[n - d - 1]:
                    original = sum(word[n - d:]) * denom - num * d
                    shifted = sum(word[n - d - 1:n - 1]) * denom - num * d
                    assert original == shifted
                    nreverse += 1
        total = num * n - denom * sum(word)
        if total <= 0:
            continue
        positives = 0
        for k in range(n):
            excess = 0
            for b in word[k:] + word[:k]:
                excess += num - denom * b
                if excess <= 0:
                    break
            else:
                positives += 1
        assert positives * num >= total
        ncycles += 1
    return nreverse, ncycles


def check_multiplier():
    """Work with t=lambda/sqrt(p), c=sqrt(p)*d0, all rational."""
    from math import comb
    count = 0
    for p in (Q(1, 2), Q(3, 4), Q(7, 8), Q(9, 10), Q(9999, 10000)):
        q = 1 - p
        # The geometric waiting time satisfies D = 1 + I*D', E I = p.
        moments = [Q(1)]
        for k in range(1, 4):
            moments.append((1 + p * sum(comb(k, j) * moments[j]
                                        for j in range(1, k))) / q)
        third = sum(comb(3, j) * q ** j * (-1) ** (3 - j) * moments[j]
                    for j in range(4))
        c = -third / (3*p)
        assert c == -(1+p)/3
        for t in (Q(1, 4), Q(1, 17), Q(1, 211), Q(1, 100000)):
            b = (1-p*t)/(1+c*t)
            assert 1-b == (b*c+p)*t
            old = 1/(1+(p+c)*t)
            residual = 1-old-(old*c+p)*t
            assert residual == -p*(p+c)*t*t*old
            if p == Q(7, 8):
                assert residual == -p*t*t*old/4
            count += 1
    return count


def main():
    pairs = [
        ((Q(7), Q(1)), (Q(14), Q(2))),
        ((Q(9999), Q(1)), (Q(19998), Q(2))),
        ((Q(87, 5), Q(3, 5)), (Q(503, 7), Q(17, 7))),
        ((Q(3, 10), Q(91, 20)), (Q(13), Q(3, 5))),
        ((Q(1, 12), Q(1, 4)), (Q(1, 12), Q(1, 4))),
    ]
    nchecks = nreverse = ncycles = 0
    for A, B in pairs:
        for h in range(1, 9):
            beta_check(A, B, h)
            nchecks += 1
    for denom, num in [(2, 1), (7, 2), (9, 1), (103, 1)]:
        for n in range(1, 11):
            a, b = reverse_and_cycles(n, denom, num)
            nreverse += a
            ncycles += b
    print(f"{check_multiplier()} multiplier checks, "
          f"{nchecks} run and affine checks, {nreverse} reverse identities, "
          f"{ncycles} cycle bounds")


if __name__ == "__main__":
    main()
