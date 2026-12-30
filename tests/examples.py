"""Two exact recursions for the first-action gap, and tests at the boundary."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from random import Random


def case(n, x, y, s, t):
    """Integer-scaled Bellman recursion independent of the exchange identity."""
    from math import lcm
    a, b, c, d = (x*s, (1-x)*s, y*t, (1-y)*t)
    den = lcm(*(v.denominator for v in (a, b, c, d)))
    a0, b0, c0, d0 = [int(den*v) for v in (a, b, c, d)]

    def shapes(i, j, k, l):
        return a0+i*den, b0+j*den, c0+k*den, d0+l*den

    @lru_cache(None)
    def unit(i, j, r):
        return prod((a0+b0+(i+v)*den)*(c0+d0+(j+v)*den) for v in range(r))

    @lru_cache(None)
    def bell(i, j, k, l):
        # The denominator contains the next r totals of each arm.
        r = n + 1 - (i+j+k+l)
        if not r:
            return 0, 0
        A, B, C, D = shapes(i, j, k, l)
        first = (A*(unit(i+j+1,k+l,r-1)+max(bell(i+1,j,k,l))) +
                 B*max(bell(i,j+1,k,l))) * (C+D+(r-1)*den)
        second = (C*(unit(i+j,k+l+1,r-1)+max(bell(i,j,k+1,l))) +
                  D*max(bell(i,j,k,l+1))) * (A+B+(r-1)*den)
        return first, second

    @lru_cache(None)
    def exchange(i, j, k, l):
        A, B, C, D = shapes(i, j, k, l)
        if i+j+k+l == n:
            return Q(A,A+B) - Q(C,C+D)
        return ((A*max(0,exchange(i+1,j,k,l)) + B*max(0,exchange(i,j+1,k,l)))/Q(A+B) +
                (C*min(0,exchange(i,j,k+1,l)) + D*min(0,exchange(i,j,k,l+1)))/Q(C+D))

    lft, rgt = bell(0,0,0,0)
    actual = Q(lft-rgt,unit(0,0,n+1))
    alt = exchange(0,0,0,0)
    lower = prod((x*s+i)/(s+i) for i in range(n))*((x*s+n)/(s+n) - (y*t+n)/(t+n))
    if actual != alt:
        raise ArithmeticError((n,x,y,s,t,actual,alt))
    for f in (unit,bell,exchange):
        f.cache_clear()
    return actual, lower


def main():
    rng = Random(1972)
    cases = []
    for n in range(13):
        for s,t in [(Q(1,13),Q(1,13)),(Q(1,7),Q(22)),(Q(3),Q(30001,10000)),
                    (Q(3,2),Q(15,4)),(Q(32),Q(56))]:
            for y in dict.fromkeys([Q(1,1000),Q(1,2),Q(999,1000),Q(2,max(3,n))]):
                if n*y <= 2:
                    for x in [y,(y+1)/2]:
                        cases.append((n,x,y,s,t))
    for _ in range(360):
        n = rng.randrange(12)
        y = Q(rng.randrange(1,1000),1000) * min(1,Q(2,max(1,n)))
        x = y+Q(rng.randrange(0,3),3)*(1-y)
        s = Q(rng.randrange(1,100),rng.randrange(1,30))
        t = s + Q(rng.randrange(0,60),rng.randrange(1,90))
        cases.append((n,x,y,s,t))
    if len(cases) != len(set(cases)):
        raise ArithmeticError("Duplicate case")
    for n,x,y,s,t in cases:
        actual, lower = case(n,x,y,s,t)
        if not (actual >= lower >= 0 and
                (actual == 0) == (x == y and (n == 0 or s == t)) and
                (n != 1 or x != y or actual == lower)):
            raise ArithmeticError((n,x,y,s,t,actual,lower))
    print(len(cases), "exact comparisons passed, including",
          sum(n*y == 2 for n,x,y,s,t in cases), "on the boundary.")
    for row in [(1,Q(1,2),Q(1,2),Q(2),Q(4)),
                (10,Q(1,5),Q(1,5),Q(5),Q(10))]:
        print("n, x, y, s, t =", *row, "gap and lower bound =", *case(*row))


if __name__ == "__main__":
    main()
