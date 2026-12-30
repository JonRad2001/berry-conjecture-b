"""Exact checks for the local sign hypotheses and the two-success identity."""
from fractions import Fraction as Q
from math import floor
from examples import case


def gap(h, a, b, c, d):
    return case(h,a/(a+b),c/(c+d),a+b,c+d)[0]


def critical():
    rows = active = inactive = 0
    for p in (Q(1,4), Q(1,3), Q(1,2), Q(51,100), Q(4,5), Q(99,100)):
        for s in (Q(1,8), Q(2), Q(9), Q(100)):
            for change in (Q(1,500), Q(2)):
                t = s + change
                a,b,c,d = p*s,(1-p)*s,p*t,(1-p)*t
                n = floor(2*floor(1/p)+5+change)+1
                if not n+s-t > 2*floor(1/p)+5:
                    raise ArithmeticError("not beyond the shifted theorem")
                g = gap(n,a,b,c,d)
                prev = gap(n-1,a,b,c,d)
                together = gap(n-2,a+1,b,c+1,d)
                failed = gap(n-1,a,b+1,c,d)
                other = gap(n-1,a,b,c+1,d)
                first = gap(n-1,a+1,b,c,d)
                if min(g,prev,together)<0 or s*max(-g,0)>(s+2)*max(-failed,0):
                    raise ArithmeticError((p,s,t,n,g,prev,together,failed))
                rows += 1
                if failed < 0 and other < 0:
                    active += 1
                    if g != p*(first+other) or first < -other:
                        raise ArithmeticError((p,s,t,n,g,first,other))
                else:
                    inactive += 1
    if not active:
        raise ArithmeticError("No active test of Critical")
    print(rows,"pairs beyond the bound.",active,"active tests of Critical.",
          inactive,"outside its hypotheses.")


def pay():
    # b+1=d and a=c includes ties after a failure.
    rows = ties = paid = 0
    for a,b in [(Q(1,4),Q(1,2)),(Q(5),Q(2)),(Q(1,2),Q(9)),(Q(7),Q(7))]:
        for c,d in ((a,b+1),(a,b+2),(a+Q(1,10),b+4),(a+1,b+6)):
            s,t = a+b,c+d
            p,q = a/s,c/t
            for m in range(10):
                if m+1+t-s > 2*floor(1/p)+5:
                    continue
                failed = gap(m,a,b+1,c,d)
                if failed < 0:
                    continue
                left = q*max(-gap(m,a,b,c+1,d),0)
                right = p*gap(m,a+1,b,c,d)
                if left > right:
                    raise ArithmeticError((m,a,b,c,d,left,right))
                rows += 1
                ties += failed == 0
                paid += left > 0
    if not ties or not paid:
        raise ArithmeticError("Missing edge or positive-cost cases")
    print(rows,"tests of payment_bound.",ties,"failure ties.",paid,"positive costs.")


if __name__ == "__main__":
    critical()
    pay()
