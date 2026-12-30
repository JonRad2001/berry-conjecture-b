"""Small independent checks for NiedrigLinear and NiedrigWege.

Use python -B niedrig.py. All checks use exact rational numbers. The signs
here come directly from the finite Bellman recursion, not a threshold test.
These examples do not test any assertion about asymptotics.
"""
from collections import defaultdict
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


@cache
def gap(n, U, V):
    """Exchange recurrence with n+1 observations."""
    if n == 0:
        return mean(U) - mean(V)
    return expectation(U, lambda A: max(0, gap(n - 1, A, V))) - expectation(
        V, lambda B: max(0, -gap(n - 1, U, B))
    )


def sgn(g, A, B):
    return int(g > 0 or g == 0 and sum(A) >= sum(B))


def update(A, bit):
    return children(A)[1-bit]


def law(A, word):
    w = Q(1)
    result = [A]
    for b in word:
        w *= mean(A) if b else 1-mean(A)
        A = update(A, b)
        result.append(A)
    return w, result


def primary(A, B, n, word_a, word_b, a, b, first):
    """Continue after one successful first entry by the unique allowed loss."""
    assert (word_a if first else word_b)[0]
    i, j = first, 1-first
    previous = first
    switches = 0
    visited = {(i, j)}
    extras = set()
    while i+j < n:
        A, B = a[i], b[j]
        h = n-i-j-1
        L, R = update(A, 0), update(B, 0)
        left = sgn(gap(h, L, B), L, B)
        right = 1-sgn(gap(h, A, R), A, R)
        assert left + right <= 1
        if not (left or right):
            extras.update(((1, i), (0, j)))
            break
        if left != previous:
            switches += 1
            assert switches <= 1
            assert (sum(A) > sum(B)) if left else (sum(B) > sum(A))
        if left:
            extras.add((0, j))
            i += 1
        else:
            extras.add((1, i))
            j += 1
        previous = left
        assert sgn(gap(h, a[i], b[j]), a[i], b[j]) == left
        visited.add((i, j))
    assert len(extras) <= 4
    return visited, extras, switches


def histories(A, B, n):
    """Exhaust pairs of words, including every compatible path detected by (3)."""
    N = K = S = 0
    words = list(product((0, 1), repeat=n))
    aw = [(w, *law(A, w)) for w in words]
    bw = [(w, *law(B, w)) for w in words]
    for x, _, a in aw:
        for y, _, b in bw:
            active = {(0, 0): set()}
            for l in range(1, n+1):
                indices = []
                for i in range(l+1):
                    j = l-i
                    sign = sgn(gap(n-l, a[i], b[j]), a[i], b[j])
                    pred = (i-sign, j-1+sign)
                    if pred not in active:
                        continue
                    active[i, j] = active[pred] | {(sign, i-1 if sign else j-1)}
                    indices.append(i)
                    if l > 1:
                        h = n-l+1
                        prior = sgn(gap(h, a[pred[0]], b[pred[1]]),
                                    a[pred[0]], b[pred[1]])
                        bit = x[i-1] if sign else y[j-1]
                        if prior != sign and not bit:
                            S += 1
                            earlier = a[pred[0]], b[pred[1]]
                            assert sum(earlier[1-sign]) > sum(earlier[sign])
                if indices:
                    assert indices == list(range(indices[0], indices[-1]+1))
            for initial in (1, 0):
                if (initial, 1-initial) not in active:
                    continue
                assert (x if initial else y)[0]
                visited, extras, _ = primary(A, B, n, x, y, a, b, initial)
                for cell, steps in active.items():
                    if (initial, 0) not in steps or cell in visited:
                        continue
                    # A second arm can also have its first step in this path.
                    i, j = cell
                    while i+j > 1:
                        sign = sgn(gap(n-i-j, a[i], b[j]), a[i], b[j])
                        i, j = i-sign, j-1+sign
                    if i != initial:
                        continue
                    assert any((x if arm else y)[index]
                               for arm, index in steps & extras)
                    K += 1
            N += 1
    gap.cache_clear()
    return N, K, S


def short_comparison(p):
    """Homogeneous equation and its independent survival integral."""
    @lru_cache(None)
    def homogeneous(h, z):
        if not h:
            return z
        return sum(prob*(max(0, homogeneous(h-1, z+step))
                         + min(0, homogeneous(h-1, z-step)))
                   for step, prob in ((1-p, p), (-p, 1-p)))

    @lru_cache(None)
    def survival(i, z):
        if not i:
            return Q(1)
        return sum(prob*survival(i-1, z+step)
                   for step, prob in ((1-p, p), (-p, 1-p))
                   if z+step >= 0)

    count = 0
    for h in range(8):
        for z in (Q(1, 200), Q(1, 10), Q(3, 5), Q(1)):
            cuts = {Q(0), z}
            for start in (0, z):
                for i in range(1, h+1):
                    for j in range(i+1):
                        val = start+j-i*p
                        if 0 < val < z:
                            cuts.add(val)
            ordered = sorted(cuts)
            total = Q(0)
            for x, y in zip(ordered, ordered[1:]):
                level = (x+y)/2
                total += (y-x)*sum(survival(i, z-level)*survival(h-i, -level)
                                    for i in range(h+1))
            assert total == homogeneous(h, z) > 0
            count += 1
    return count


def reverse_change(p, n, r):
    """Erase the unique success per marked interval after a stopping time."""
    words = list(product((0, 1), repeat=n))

    def windows(w):
        # A stopping rule in reverse reading order, independent of next block.
        d = 0
        low = 0
        X = Q(0)
        while d < n:
            X += p-w[d]
            d += 1
            if X < low:
                low = X
                if d+r <= n:
                    yield d
                    for j in range(d, d+r):
                        X += p-w[j]
                    d += r
                    low = min(low, X)

    def prob(w):
        return p**sum(w)*(1-p)**(n-sum(w))

    mass = defaultdict(Q)
    for w in words:
        out = list(w)
        count = 0
        for d in windows(out):
            if sum(out[d:d+r]) == 1:
                out[d:d+r] = [0]*r
                count += 1
        assert sum(w)-sum(out) == count
        mass[tuple(out)] += prob(w)
    k = 0
    for w in words:
        stops = list(windows(w))
        if not stops or any(sum(w[d:d+r]) for d in stops):
            continue
        assert mass[w] == prob(w)*(1+r*p/(1-p))**len(stops)
        k += 1
    return k


def derivative_check(A, B, n):
    """Compare (17) with the Bellman derivative for the same tie choices."""
    p = mean(A)
    s = sum(A)

    @lru_cache(None)
    def forced(h, u, v, arm):
        a = u if arm else v
        x = mean(a)
        dx = (p-x)/sum(a) if arm else Q(0)
        if h == 0:
            return x, dx
        success, loss = children(a)
        if arm:
            y, dy = optimal(h-1, success, v)
            z, dz = optimal(h-1, loss, v)
        else:
            y, dy = optimal(h-1, u, success)
            z, dz = optimal(h-1, u, loss)
        return x+x*y+(1-x)*z, dx*(1+y-z)+x*dy+(1-x)*dz

    def optimal(h, u, v):
        first = forced(h, u, v, 1)
        second = forced(h, u, v, 0)
        return first if sgn(first[0]-second[0], u, v) else second

    a, da = forced(n, A, B, 1)
    b, db = forced(n, A, B, 0)
    assert a-b == gap(n, A, B)
    total = Q(0)
    states = {(A, B): Q(1)}
    for h in range(n, -1, -1):
        next_states = defaultdict(Q)
        for (u, v), mass in states.items():
            raw = u[0]-A[0]-p*(sum(u)-s)
            d = Q(1)
            if h:
                up, down = children(u)
                d = max(0, gap(h-1, up, v))-max(0, gap(h-1, down, v))
            total += mass*raw*d/sum(u)**2
            if h:
                for arm in (0, 1):
                    for bit in (0, 1):
                        U, V = (update(u, bit), v) if arm else (u, update(v, bit))
                        if sgn(gap(h-1, U, V), U, V) == arm:
                            prob = mean(u if arm else v)
                            next_states[U, V] += mass*(prob if bit else 1-prob)
        states = next_states
    assert total == db-da
    forced.cache_clear()
    gap.cache_clear()


def stationary(m):
    """Lattice steps m,-1 in units of p before division by sqrt(1-p)."""
    chance = Q(1, m+1)
    up_mean = Q(m+1, 2)

    @lru_cache(None)
    def profile(z, a, b):
        if z < 0:
            return -profile(-z, b, a)
        # Descending height supported on 0,1. Its mean cancels the
        # constant renewal mass at every nonnegative lattice point.
        total = Q(0)
        for j in range(1+int(z/a)):
            w = z-a*j
            cutoff = min(m, int(w/b))
            total += (b*cutoff*(cutoff+1)/2+(m-cutoff)*w)/m
        return total/up_mean

    checks = 0
    for a, b in ((Q(1), Q(1)), (Q(6, 5), Q(4, 5))):
        for z in (Q(0), Q(1, 10), Q(1), Q(m, 3), Q(m), Q(3*m, 2)):
            for val in (z, -z):
                rhs = sum(prob*(max(0, profile(val+a*step, a, b))
                                +min(0, profile(val-b*step, a, b)))
                          for step, prob in ((m, chance), (-1, 1-chance)))
                assert rhs == profile(val, a, b)
                checks += 1
        # The right derivative at zero is exactly 2p for this lattice.
        assert profile(Q(1, 100), a, b)*100 == 2*chance
    profile.cache_clear()
    return checks


def ratio_checks():
    count = 0
    for p in (Q(1, 7), Q(1, 29), Q(1, 97)):
        for mass in (Q(300), Q(1201, 2)):
            A = mass*p, mass*(1-p)
            for m in (1, 5, 12, 31):
                ratios = []
                for k in range(m+1):
                    prob, _ = law(A, [1]*k+[0]*(m-k))
                    ratios.append(prob/(p**k*(1-p)**(m-k)))
                    if k:
                        assert (ratios[k] >= ratios[k-1]) == (k-1 >= p*(m-1))
                k = -(-p*(m-1)//1)
                assert ratios[k] == min(ratios)
                lower = ((mass*p-1)/(p*(mass-1)))**k
                lower *= ((mass*(1-p)-1)/((1-p)*(mass-1)))**(m-k)
                assert min(ratios) >= lower
                count += 1
    return count


def main():
    H = B = S = 0
    for p, s, t in [
            (Q(1, 101), Q(110), Q(110)),
            (Q(1, 10), Q(2), Q(2)),
            (Q(1, 8), Q(3), Q(13, 4)),
            (Q(1, 6), Q(12), Q(49, 4)),
            (Q(1, 5), Q(16), Q(16))]:
        A, E = (s*p, s*(1-p)), (t*p, t*(1-p))
        n = 5
        assert gap(n-1, update(A, 0), E) < 0
        assert gap(n-1, A, update(E, 0)) > 0
        h, b, r = histories(A, E, n)
        H += h
        B += b
        S += r
    # After one success and three losses on the smaller arm, switching via
    # a loss on the larger arm is possible. The theorem only rules out the
    # opposite direction, and both initial loss children here are inactive.
    x = Q(21001, 100000)
    A, E = (20*x, 20*(1-x)), (Q(1), Q(5))
    assert gap(4, update(A, 0), E) < 0 and gap(4, A, update(E, 0)) > 0
    assert gap(1, A, (Q(2), Q(8))) < 0
    assert gap(0, update(A, 0), (Q(2), Q(8))) > 0
    h, b, r = histories(A, E, 5)
    assert r > 0
    H += h
    B += b
    S += r
    print(H, "pairs of words,", B, "paths off the primary route,",
          S, "switches on failure")
    count = 0
    for p in (Q(1, 101), Q(1, 7), Q(3, 11), Q(5, 8)):
        for s, t in ((Q(7), Q(7)), (Q(11), Q(12)), (Q(17, 7), Q(33, 5))):
            for d in (1, 2, 4, 6):
                derivative_check((s*p, s*(1-p)), (t*p, t*(1-p)), d)
                count += 1
    print(count, "derivative checks,", ratio_checks(), "word likelihood bounds")
    print(sum(stationary(m) for m in (5, 31, 127)), "stationary lattice checks")
    print(sum(short_comparison(Q(1, k)) for k in (3, 11, 57, 277)),
          "homogeneous survival integrals")
    print(sum(reverse_change(Q(1, k), 9, r)
              for k in (9, 20) for r in (2, 3)),
          "reverse likelihood changes")


if __name__ == "__main__":
    main()
