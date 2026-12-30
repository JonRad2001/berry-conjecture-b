"""Exact finite checks of (11) and (12) in Leiter.md.

Uses the homogeneous two-walk recursion of Rishi Popawala, Step 25.
Here a and b are integer step sizes. Scaling both by the same positive
factor to variance one does not change either identity.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache


def check(a, b, N):
    p = F(b, a + b)
    steps = ((a, p), (-b, 1 - p))
    plus = [None]
    minus = [None]
    for target, positive in [(plus, True), (minus, False)]:
        live = {0: F(1)}
        for _ in range(N):
            nxt = defaultdict(F)
            end = defaultdict(F)
            for x, w in live.items():
                for step, prob in steps:
                    y = x + step
                    if (y > 0) == positive:
                        end[abs(y)] += w * prob
                    else:
                        nxt[y] += w * prob
            target.append(end)
            live = nxt

    # (1-k_+)^{-2}, (1-k_-)/(1-k_+)
    inv = [F(1)]
    for h in range(1, N + 1):
        inv.append(sum(sum(plus[i].values()) * inv[h-i] for i in range(1, h+1)))
    inv2 = [sum(inv[i] * inv[h-i] for i in range(h+1)) for h in range(N+1)]
    ratio = [inv[h] - sum(sum(minus[i].values()) * inv[h-i]
                          for i in range(1, h+1)) for h in range(N+1)]

    # Descending weak renewal measure indexed by time and height.
    U = [{0: F(1)}]
    for h in range(1, N+1):
        row = defaultdict(F)
        for i in range(1, h+1):
            for x, w in minus[i].items():
                for y, v in U[h-i].items():
                    row[x+y] += w * v
        U.append(row)

    @lru_cache(None)
    def direct(h, z):
        if h == 0:
            return z, F(1)
        value = slope = F()
        for step, prob in steps:
            x, dx = direct(h-1, z+step)
            y, dy = direct(h-1, z-step)
            if x >= 0:
                value += prob * x
                slope += prob * dx
            if y < 0:
                value += prob * y
                slope += prob * dy
        return value, slope

    count = 0
    for z in [F(i, 2) for i in range(2 * max(a, b) + 5)]:
        for slope in (False, True):
            func = (lambda x: F(x >= 0)) if slope else (lambda x: max(x, 0))

            def used(h, y):
                return sum(w * func(y - x) for x, w in U[h].items())

            coeff = [used(h, z) - sum(w * used(h-i, z-x)
                     for i in range(1, h+1) for x, w in plus[i].items())
                     for h in range(N+1)]
            acc = F()
            for h in range(N+1):
                terms = ratio if slope else inv2
                val = sum(terms[i] * coeff[h-i] for i in range(h+1))
                acc = acc + val if slope else val
                ref = direct(h, z)[slope]
                assert acc == ref, (a, b, h, z, slope, acc, ref)
                count += 1
    return count


if __name__ == "__main__":
    total = sum(check(a, b, 8) for a, b in
                [(1, 1), (2, 1), (1, 2), (3, 5), (5, 3), (6, 1), (1, 6)])
    print("Exact value and right-derivative checks:", total)
