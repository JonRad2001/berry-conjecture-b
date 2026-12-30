"""Two exact recursions for the integer difference lemma and its price bound."""
from fractions import Fraction as Q
from functools import lru_cache
from random import Random

from examples import case


@lru_cache(None)
def gap(n, a, b, c, d):
    return case(n, a/(a+b), c/(c+d), a+b, c+d)[0]


def check(n, a, b, c, d):
    if (a-c).denominator != 1 or min(a, b, c, d) <= 0:
        raise ArithmeticError("Invalid input")
    after = gap(n, a, b+1, c, d)
    before = gap(n+1, a, b, c, d)
    if a+b <= c+d and max(after, 0) > max(before, 0):
        raise ArithmeticError(("clipped", n, a, b, c, d))
    if b > d:
        return "clipped only"
    win = gap(n, a+1, b, c, d)
    p, y = a/(a+b), c/(c+d)
    cost = y*max(-gap(n, a, b, c+1, d), 0)+(1-y)*max(-gap(n, a, b, c, d+1), 0)
    spread = max(win, 0) - max(after, 0)
    expected = p*max(win, 0)+(1-p)*max(after, 0)
    if before <= after or before != expected-cost or min(expected, cost) > p*spread:
        raise ArithmeticError(("descent", n, a, b, c, d))
    if after >= 0 and not cost < p*spread:
        raise ArithmeticError(("price", n, a, b, c, d))
    return "positive" if after > 0 else "tie" if after == 0 else "negative"


def main():
    inputs = []
    rng = Random(19721230)
    for n in range(10):
        for a,b in [(Q(1,11), Q(9,8)), (Q(1), Q(1)), (Q(103,7), Q(5,2))]:
            for i,j in [(0,0), (0,1), (0,2), (1,1), (2,1), (2,7), (1,-1)]:
                if b+j > 0:
                    inputs.append((n,a,b,a+i,b+j))
        for _ in range(15):
            c = Q(rng.randrange(1,150),rng.randrange(1,28))
            b = Q(rng.randrange(1,150),rng.randrange(1,28))
            a = c+rng.randrange(1,9)
            d = b+Q(rng.randrange(0,200),rng.randrange(1,50))
            inputs.append((n,a,b,c,d))
    counts = {}
    if len(set(inputs)) != len(inputs):
        raise ArithmeticError("Duplicate input")
    for args in inputs:
        key = check(*args)
        counts[key] = counts.get(key, 0)+1
        gap.cache_clear()
    if set(counts) != {"clipped only", "positive", "tie", "negative"}:
        raise ArithmeticError("Missing sign or clipped case")
    print(len(inputs), "exact instances including the failure-child signs", counts)


if __name__ == "__main__":
    main()
