"""Exact check of (29) in Linear.md by two independent evaluations.

A direct differentiated Bellman recursion is compared with sums over
independent stacks and 0/1 weights. Credits: Berry's exchange formula,
Popawala's coupled paths and our earlier numerical sensitivity calculations.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product


def check(n, p, s, t):
    def get(i, k, j, l):
        x = (p*s+k)/(s+i)
        y = (p*t+l)/(t+j)
        return x, y, (k-p*i)/(s+i)**2

    @lru_cache(None)
    def values(i, k, j, l):
        # One prescribed first action, followed by an optimal continuation.
        # Derivative signs are -d/ds. Ties are assigned to arm A.
        x, y, dx = get(i, k, j, l)

        def best(ii, kk, jj, ll):
            if ii+jj > n:
                return F(0), F(0)
            a, b = values(ii, kk, jj, ll)
            return a if a[0] >= b[0] else b

        av, ad = best(i+1, k+1, j, l)
        bv, bd = best(i+1, k, j, l)
        cv, cd = best(i, k, j+1, l+1)
        dv, dd = best(i, k, j+1, l)
        A = (x + x*av + (1-x)*bv, dx*(1+av-bv) + x*ad + (1-x)*bd)
        B = (y + y*cv + (1-y)*dv, y*cd + (1-y)*dd)
        return A, B

    def gap(*args):
        a, b = values(*args)
        return a[0] - b[0]

    def stacks(m):
        for row in product([0, 1], repeat=n):
            pref = [0]
            prob = F(1)
            for i, win in enumerate(row):
                x = (m*p+pref[-1])/(m+i)
                prob *= x if win else 1-x
                pref.append(pref[-1]+win)
            yield pref, prob

    @lru_cache(None)
    def cost(i, k, j, l):
        if i+j == n:
            return F(1)
        return max(gap(i+1, k+1, j, l), 0)-max(gap(i+1, k, j, l), 0)

    @lru_cache(None)
    def term(i, k, j, l):
        return gap(i, k, j, l) >= 0, (k-p*i)/(s+i)**2 * cost(i, k, j, l)

    expectation = F(0)
    for X, px in stacks(s):
        for Y, py in stacks(t):
            w = {(0, 0): 1}
            val = F(0)
            for r in range(1, n+1):
                for i in range(r+1):
                    j = r-i
                    own, v = term(i, X[i], j, Y[j])
                    w[i, j] = w.get((i-1, j) if own else (i, j-1), 0)
                    if w[i, j]:
                        val += v
            expectation += px * py * val
    a, b = values(0, 0, 0, 0)
    assert a[1]-b[1] == expectation, (n, p, s, t, a[1]-b[1], expectation)
    values.cache_clear()
    term.cache_clear()
    cost.cache_clear()
    return 1


if __name__ == "__main__":
    total = sum(check(n, p, s, t) for n in range(1, 6)
                for p in (F(1, 7), F(1, 3), F(1, 2), F(3, 5), F(6, 7))
                for s, t in [(F(2, 5), F(8, 3)), (F(5), F(5)), (F(100), F(101))])
    print("Exact independent Bellman and weighted-stack comparisons:", total)
