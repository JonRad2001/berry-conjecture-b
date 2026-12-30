"""Exact counterexamples to a fractional version of the indifference test."""
from fractions import Fraction as Q
from examples import case


def value(x,s,y,t):
    return case(1,x,y,s,t)[0]


def step(x,s,y,t,z):
    return (x*value(x+z*(1-x)/s,s,y,t)
            +y*value(x,s,(y*t+z)/(t+z),t+z))


def check(x,s,y,t,z):
    if not (0 < x < y < 1 and 1 < s < t and 0 < z < 1):
        raise ArithmeticError("Invalid parameters")
    tie,short,full = value(x,s,y,t),step(x,s,y,t,z),step(x,s,y,t,Q(1))
    if not (tie == 0 and short < 0 < full):
        raise ArithmeticError((x,s,y,t,z,tie,short,full))
    return tie,short,full


def main():
    small=check(Q(1,5),Q(5),Q(2,9),Q(9),Q(1,2))
    if small != (0,Q(-16,64125),Q(23,3375)):
        raise ArithmeticError(small)
    print("Half-step example:",*small)
    strict = check(Q(1,5),Q(5),Q(2,9),Q(91,10),Q(1,2))
    if strict != (0,Q(-277,2727000),Q(2393,340875)):
        raise ArithmeticError(strict)
    print("Half-step with unique continuations:",*strict)
    steps = {Q(a,b) for b in range(2,33) for a in range(1,b)}
    steps.update((Q(1,10**18),1-Q(1,10**18)))
    for z in sorted(steps):
        x = z*(1-z)/4
        for extra in (Q(1,10**6),Q(100),Q(10**15)):
            s = 4/(x*(1-z))+extra
            t = (1+x)*(s+1)/(1-x)
            y = x*(t+1)/t
            _,_,full = check(x,s,y,t,z)
            if t*full != x*(x*x+(1+x)*(y-x)+(1+x)/s):
                raise ArithmeticError("Failed the exact full-step identity")
            u = t+Q(1,4)
            check(x,s,y,u,z)
            if not (x*s/(s+1) < y < (x*s+1)/(s+1) and x < y*u/(u+1)):
                raise ArithmeticError("Non-strict continuation at the initial tie")
    print(len(steps),"different fractions.",3*len(steps),"boundary examples and",
          3*len(steps),"with unique continuation choices.")


if __name__=="__main__":
    main()
