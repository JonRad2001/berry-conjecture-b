"""Exact finite checks of Linear.md, sections 3 and 5.

Use lattice steps (m,-1) and (1,-m), in units before division by sqrt(m).
The ladder heights follow immediately by factoring 1-P.  The normalization
does not affect the homogeneous equations; the intercept scales linearly.
"""
from functools import lru_cache
from fractions import Fraction as F


def model(m, reflected):
    if reflected:
        step = [(1, F(m, m+1)), (-m, F(1, m+1))]
        down = [(j, F(1, m+1)) for j in range(m+1)]
        up = [(1, F(1))]
    else:
        step = [(m, F(1, m+1)), (-1, F(m, m+1))]
        down = [(0, F(1, m+1)), (1, F(m, m+1))]
        up = [(j, F(1, m)) for j in range(1, m+1)]
    # Laurent-polynomial factorization 1-P=(1-A)(1-B).
    c = {}
    for j, p in up:
        c[j] = c.get(j, 0)+p
    for j, p in down:
        c[-j] = c.get(-j, 0)+p
    for i, p in up:
        for j, q in down:
            c[i-j] = c.get(i-j, 0)-p*q
    assert {j: p for j, p in c.items() if p} == dict(step)

    @lru_cache(None)
    def renewal(n):
        if n < 0:
            return F(0)
        return (int(n == 0)+sum(p*renewal(n-j) for j, p in down if j))/(1-down[0][1])

    md = sum(j*p for j, p in down)
    mu = sum(j*p for j, p in up)
    bd = sum(j*j*p for j, p in down)/(2*md)
    bu = sum(j*j*p for j, p in up)/(2*mu)

    @lru_cache(None)
    def P(z, a, b, order):
        # Four primitives allow exact integration against the four shifts.
        if z <= 0:
            return F(0)
        val = F(0)
        from math import factorial
        for k in range(1+int(z/a)):
            w = z-a*k
            val += renewal(k)*sum(p*(w**(order+1)-max(0, w-b*j)**(order+1))
                                  for j, p in up)
        return val*md/(mu*factorial(order+1))

    def Q(z, a, b):
        return P(z, a, b, 0)-P(-z, b, a, 0)

    def smooth(z, a, b):
        # For each coordinate, integrate f(x+s*B) against the residual
        # law Pr(H_->r)/md.  This uses scaled finite differences of a
        # primitive of f, avoiding numerical quadrature.
        terms = {F(0): F(1)}
        for s in [a, -a, b, -b]:
            nxt = {}
            for x, val in terms.items():
                for j, prob in down:
                    if not j:
                        continue
                    v = val*prob/(s*md)
                    nxt[x+s*j] = nxt.get(x+s*j, 0)+v
                    nxt[x] = nxt.get(x, 0)-v
            terms = {x: val for x, val in nxt.items() if val}
        return sum((P(z+x, a, b, 4)-P(-z-x, b, a, 4))*val
                   for x, val in terms.items())

    nharm = nmean = 0
    for a, b in [(F(1), F(1)), (F(6, 5), F(4, 5)), (F(3, 4), F(5, 4))]:
        for r in range(-13, 14):
            z = F(r*m, 7)
            expected = sum(prob*(max(0, Q(z+a*j, a, b))+min(0, Q(z-b*j, a, b)))
                           for j, prob in step)
            assert expected == Q(z, a, b)
            nharm += 1
        for r in [0, 1, 3]:
            z = F(5*m)+F(r, 7)
            dpos = b*bd-b*b/a*bu
            dneg = -a*bd+a*a/b*bu
            assert smooth(z, a, b) == b*z/a+dpos
            assert smooth(-z, a, b) == -a*z/b+dneg
            nmean += 2
    P.cache_clear()
    renewal.cache_clear()
    return nharm, nmean


def check_moments():
    # Coefficient identity for S M'=lambda E[theta(1-theta)e^(lambda(theta-q))].
    from math import comb
    ncheck = 0
    for u, v in [(F(2), F(5)), (F(1, 4), F(2, 3)), (F(9, 2), F(1))]:
        s = u+v
        q = u/s
        ordinary = [F(1)]
        for k in range(15):
            ordinary.append(ordinary[-1]*(u+k)/(s+k))

        def central(power, offset):
            return sum(comb(power, l)*(-q)**(power-l)*ordinary[l+offset]
                       for l in range(power+1))
        for k in range(1, 14):
            assert s*central(k+1, 0) == k*(central(k-1, 1)-central(k-1, 2))
            ncheck += 1
    return ncheck


if __name__ == "__main__":
    counts = [model(m, reflected) for m in [1, 2, 3] for reflected in (False, True)]
    print("Stationary exchanges and four-fold smoothed intercepts:",
          tuple(sum(x) for x in zip(*counts)))
    print("Beta moment coefficients:", check_moments())
