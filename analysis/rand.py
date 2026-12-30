"""Exact local checks for Hilfssaetze.md, sections 2 and 3.

No files or libraries beyond Python's standard library. The checks do not
prove probabilistic or asymptotic bounds.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import accumulate, product


def levels(n):
    for k in range(n+1):
        for i in range(k+1):
            yield i, k-i


def interval(n, pi):
    """Check all active intervals and the two boundary search rules."""
    left, right = [0], [0]
    active = {(0, 0): True}
    other_parent = False
    for k in range(1, n+1):
        a = []
        for i in range(k+1):
            j = k-i
            parent = (i-1, j) if pi[i, j] else (i, j-1)
            active[i, j] = active.get(parent, False)
            if active[i, j]:
                a.append(i)
        if not a:
            assert not any(active.get((i, k-i), False) for i in range(k+1))
            break
        assert a == list(range(a[0], a[-1]+1))
        left.append(left[-1]+int(pi[left[-1], k-left[-1]]))
        right.append(right[-1]+int(pi[right[-1]+1, k-right[-1]-1]))
        assert (left[-1], right[-1]) == (a[0], a[-1])
        if left[-1] > left[-2] and not pi[left[-1], k-left[-1]]:
            other_parent = True
    return left, right, other_parent


def check_intervals(n):
    points = list(levels(n))[1:]
    other = 0
    for choices in product((False, True), repeat=len(points)):
        _, _, x = interval(n, dict(zip(points, choices)))
        other += int(x)
    return 2**len(points), other


def check_blocks(n):
    """Check the unscaled block inequalities on every pair of words.

    Integer units. The arbitrary tie strip is [-2, 2]. The same unused
    next B observation is used for every rejected B test in each block.
    """
    shifts = {(i, j): (2*j-i)*(n+2-i-j) for i, j in levels(n)}
    last = list(product((False, True), repeat=n))
    samples = 0
    for A, B in product(last, repeat=2):
        X = [0]+list(accumulate(17 if x else -13 for x in A))
        Y = [0]+list(accumulate(19 if x else -11 for x in B))
        z = {(i, j): X[i]-Y[j]+shifts[i, j] for i, j in levels(n)}
        pi = {(i, j): z[i, j] >= ((3*i+2*j)%5-2) for i, j in levels(n)}
        left, right, _ = interval(n, pi)

        for swap in (False, True):
            path = [t-r for t, r in enumerate(right)] if swap else left
            height = Y if swap else X

            def value(i, j):
                return -z[j, i] if swap else z[i, j]

            def theta(i, j):
                return -shifts[j, i] if swap else shifts[i, j]

            for end in range(min(n, len(path))):
                a, b = path[end], end-path[end]
                top = value(a, b+1)
                if abs(top) > 25:
                    continue
                samples += 1
                t = 0
                while t < end:
                    if path[t+1] == path[t]:
                        t += 1
                        continue
                    d, j = path[t], t-path[t]
                    while t < end and path[t+1] > path[t]:
                        t += 1
                    e = path[t]
                    bound = 25 if t == end else 2
                    assert value(e, j+1) <= bound
                    for k in range(d, e):
                        assert value(k, j+1) >= -2
                        loss = sum(abs(theta(r+1, j+1)-theta(r, j+1))
                                   for r in range(k, e))
                        assert height[k] >= height[e]-2-bound-loss
    return samples


def check_jensen(n, first):
    """Roll out the exact beta exchange against arbitrary averaged values."""
    def prob(i, s, a):
        return F((3 if a else 5)+s, (8 if a else 11)+i)

    def next_states(i, s, j, r, a):
        p = prob(i, s, a) if a else prob(j, r, a)
        if a:
            return [(p, (i+1, s+1, j, r)), (1-p, (i+1, s, j, r))]
        return [(p, (i, s, j+1, r+1)), (1-p, (i, s, j+1, r))]

    @lru_cache(None)
    def data(i, s, j, r):
        z = prob(i, s, True)-prob(j, r, False)
        base = z+F((j-i)*(n+1-i-j), 65)
        # Asymmetric three-point shift just to test the decomposition.
        shift = [F(-3, 10), F(-1, 10), F(2, 5)] if i+j >= first else [F(0)]
        vals = [(base+q)*(1+abs(base+q)) for q in shift]
        v = sum(vals)/len(vals)
        plus = sum(max(F(0), y) for y in vals)/len(vals)
        jensen = plus-max(0, v)
        assert jensen >= 0
        actual = z
        mixed_residual = F(0)
        if i+j < n:
            actual = F(0)
            mixed_residual = -v
            for a in (True, False):
                for weight, key in next_states(i, s, j, r, a):
                    value, comp, _, jens, _ = data(*key)
                    actual += weight*(max(0, value) if a else min(0, value))
                    part = (max(0, comp)+jens if a else min(0, comp)-jens)
                    mixed_residual += weight*part
        pi = ((max(0, actual)-max(0, v))/(actual-v)
              if actual != v else F(int(v > 0)))
        assert 0 <= pi <= 1
        return actual, v, pi, jensen, mixed_residual

    root, app = data(0, 0, 0, 0)[:2]
    totals = [F(0)]*3
    states = {(0, 0, 0, 0): [F(0), F(0)]}
    for depth in range(n+1):
        new = {}
        for node, (prev_a, prev_b) in states.items():
            d, val, pi, jensen, residual = data(*node)
            # Absolute weights include the probability of both prefixes.
            weight = prev_a*pi+prev_b*(1-pi) if depth else F(1)
            totals[0] += weight*residual
            totals[1] += (prev_b-prev_a)*jensen
            if depth == n:
                totals[2] += weight*(d-val)
                continue
            for a in (True, False):
                for mass, nxt in next_states(*node, a):
                    row = new.setdefault(nxt, [F(0), F(0)])
                    row[0 if a else 1] += weight*mass
        states = new
    assert root-app == sum(totals)
    return int(bool(totals[1]))


def renewal():
    """Check exact constant e after ladder smoothing for p=1/2.

    Weak descending ladder height is 0 or 1. The renewal measure then has
    mass 2 at each nonnegative integer, and the residual law is uniform.
    The positive half-line expression uses H_+=1 and ell_-/ell_+=1/2.
    """
    def integrated_gap(t, a, b):
        # Primitive from -infinity of min(b,t+) - min(b,(b/a)t+).
        A = max(F(0), t)
        return (A*A-max(0, A-b)**2 - (b/a)*(A*A-max(0, A-a)**2))/2

    checked = 0
    for a, b in [(F(1), F(1)), (F(4, 5), F(7, 6)),
                 (F(7, 4), F(2, 3)), (F(21, 20), F(19, 20))]:
        for i in range(60, 120):
            z = F(i, 11)
            total = sum((integrated_gap(z-k*a, a, b)-
                         integrated_gap(z-(k+1)*a, a, b))/a
                        for k in range(1+int(z/a)))
            assert total == b*(a-b)/(2*a)
            checked += 1
    return checked


if __name__ == "__main__":
    print("All binary arrays and left moves with other selected parent:", check_intervals(4))
    print("Near-boundary candidates checked in both directions:", check_blocks(6))
    print("Nonzero Jensen terms in exact rollouts:",
          sum(check_jensen(n, k) for n in range(2, 8) for k in range(1, n+1)))
    print("Renewal integrals:", renewal())
