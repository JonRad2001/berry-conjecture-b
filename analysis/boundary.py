"""Two exact integer recurrences at the 91-pull boundary in HoheMittel.md.

A layer contains all states with a fixed total number of past observations.
Both computations use the common denominator (S)_h (T)_h at a node with h
remaining pulls and current masses S,T. Only adjacent layers are stored.
"""
from fractions import Fraction
from math import prod

def solve(a, b, c, d, N, exchange):
    # At h=0 the Bellman continuation value is zero. At h=1 the
    # exchange formula is initialized separately by the two current means.
    previous = None
    for h in range(1, N+1):
        layer = []
        for i in range(N-h+1):
            j = N-h-i
            S,T = a+b+i,c+d+j
            den = prod(range(S,S+h))*prod(range(T,T+h))
            unit_a, unit_b = den//S, den//T
            wa, wb = T+h-1, S+h-1
            block = []
            for k in range(i+1):
                u,v = a+k,b+i-k
                immediate = u*unit_a
                row = []
                if previous is not None:
                    af, aw = previous[i+1][k], previous[i+1][k+1]
                    other = previous[i][k]
                for l in range(j+1):
                    r,z = c+l,d+j-l
                    if h == 1:
                        left,right = immediate,r*unit_b
                    elif exchange:
                        left = wa*(u*max(aw[l],0)+v*max(af[l],0))
                        right = wb*(r*max(-other[l+1],0)+z*max(-other[l],0))
                    else:
                        left = immediate + wa*(u*aw[l]+v*af[l])
                        right = r*unit_b + wb*(r*other[l+1]+z*other[l])
                    if h == N:
                        return Fraction(left-right,den)
                    row.append(left-right if exchange else max(left,right))
                block.append(row)
            layer.append(block)
        previous = layer

if __name__ == "__main__":
    assert __debug__
    for inputs in [(1,1,1,1,4), (1,1,2,2,2), (9,1,54,6,91)]:
        g = solve(*inputs,False)
        assert g == solve(*inputs,True)
        if inputs[-1]==91:
            assert Fraction(29040995,10**9)<g<Fraction(29040997,10**9)
        elif inputs[-1]==2:
            assert g == Fraction(1,30)
        else:
            assert g == 0
        print(inputs, "Bellman and exchange agree.", float(g))
