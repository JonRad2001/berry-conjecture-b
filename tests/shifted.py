"""Additional shifted-range cases. Both recursions use exact arithmetic."""
from fractions import Fraction as Q
from math import floor
from random import Random

from examples import case


def cap(y):
    return 2 * floor(1 / y) + 5


def main():
    rows = set()
    for y in [Q(1,2), Q(1,2)+Q(1,10000), Q(1,2)-Q(1,10000),
              Q(1,3), Q(1,3)+Q(1,10000), Q(1,4), Q(3,4), Q(999,1000)]:
        for x in [y, (1+y)/2]:
            for delta in [Q(0), Q(1,10000), Q(1), Q(3,2), Q(3)]:
                for s in [Q(1,12), Q(9,2), Q(35)]:
                    n = floor(cap(y)+delta)
                    rows.add((n,x,y,s,s+delta))
    rnd = Random(197230)
    while len(rows) < 400:
        y = Q(rnd.randrange(1,2000),2000)
        x = y+(1-y)*Q(rnd.randrange(4),4)
        n = rnd.randrange(3,15)
        if n*y <= 2:
            continue
        s = Q(rnd.randrange(1,300),rnd.randrange(1,50))
        t = s + max(0,n-cap(y)) + Q(rnd.randrange(100),rnd.randrange(1,2000))
        rows.add((n,x,y,s,t))
    boundary = equal = 0
    for n,x,y,s,t in sorted(rows):
        if not (n*y>2 and n+s-t<=cap(y) and 0<y<=x<1 and 0<s<=t):
            raise ArithmeticError(("invalid instance",n,x,y,s,t))
        actual, lower = case(n,x,y,s,t)
        if not (actual>=lower>=0 and (actual==0)==(x==y and s==t)):
            raise ArithmeticError((n,x,y,s,t,actual,lower))
        boundary += n+s-t == cap(y)
        equal += actual == 0
    print(len(rows), "exact comparisons beyond two.",
          boundary, "at the new boundary.", equal, "exact ties.")
    # A pointwise comparison can fail outside the range. Neither
    # history is asserted to be reachable by an optimal policy.
    s,t,y = Q(1),Q(2),Q(9,16)
    i,k,j,l = 2,1,16,9
    x1,x2 = (s*y+k)/(s+i),(t*y+k)/(t+i)
    y1,y2 = (s*y+l)/(s+j),(t*y+l)/(t+j)
    g1 = case(1,x2,y1,t+i,s+j)[0]
    g2 = case(1,x1,y2,s+i,t+j)[0]
    if (g1,g2)!=(Q(1,512),Q(-1,1024)):
        raise ArithmeticError((g1,g2))
    print("Outside the range, isolated failure branch:",g1,g2)
    for row in [(7,Q(3,4),Q(3,4),Q(3),Q(4)),
                (12,Q(1,2),Q(1,2),Q(2),Q(5)),
                (15,Q(1,4),Q(1,4),Q(6),Q(8))]:
        print("n, x, y, s, t =",*row,"gap and lower bound =",*case(*row))


if __name__ == "__main__":
    main()
