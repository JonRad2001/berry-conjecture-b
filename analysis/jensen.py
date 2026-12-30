"""Exact coefficient tests for the one-pull improvement. Python 3, no dependencies."""
from collections import Counter
from itertools import product

class P:
    zero = (0,0,0)
    def __init__(self,v=0):
        self.c = v if isinstance(v,dict) else {P.zero: v}
    def cast(v):
        return v if isinstance(v,P) else P(v)
    def __add__(self,v):
        c = Counter(self.c)
        c.update(P.cast(v).c)
        return P(dict(c))
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.c.items()})
    def __sub__(self,v):
        return self+(-v)
    def __rsub__(self,v):
        return -self+v
    def __mul__(self,v):
        c = Counter()
        for (u,l,z),a in self.c.items():
            for (r,s,b),t in P.cast(v).c.items():
                c[u+r,l+s,z+b] += a*t
        return P(dict(c))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        if n==0: return P(1)
        if n==1: return self
        q=self**(n//2)
        return q*q*self if n%2 else q*q
    def report(self,label):
        c={k:v for k,v in self.c.items() if v}
        neg={k:v for k,v in c.items() if v<0}
        print(label,len(c),len(neg),c.get(P.zero,0),min(c.values()),max(c.values()),list(neg.items())[:10])
        return not neg and c.get(P.zero,0)>0

def check():
    # L=(1+2u)/(1+u), E=l/(3(1+l)), z=z.  r common denominator 9(1+u)(1+l).
    u,l,z=[P({k:1}) for k in [(1,0,0),(0,1,0),(0,0,1)]]
    r=9*(1+u)*(1+l)
    L=9*(1+2*u)*(1+l)
    E=3*(1+u)*l
    p=r-E
    M=6*(1+2*u)*(1+l)-(1+u)*l
    assert (3*M-2*L+E).c=={} or all(v==0 for v in (3*M-2*L+E).c.values())
    A=p*z+M; B=r*z+M; C=r*(z+1); D=r*z+L
    # F = L(L-E)/(2AB) - (L-r)r/(CD)
    ok=(L*(L-E)*C*D-2*(L-r)*r*A*B).report('positive')
    ef=(L*(L-E)*(p**2*B**2+p*r*A*B+r**2*A**2)*C**3*D**3
        -2*(L-r)*r**3*(D**2+C*D+C**2)*A**3*B**3)
    ok=ef.report('convex') and ok
    b=z;z=b+1
    A=p*z+M; B=r*z+M; C=r*(z+1); D=r*z+L
    # 2F > L(L-r)/(2p(b+1)(rb+L+2r)) (1+E/(r(b+2)))
    center=((L*(L-E)*C*D-2*(L-r)*r*A*B)*2*p*(b+1)*(r*b+L+2*r)*r*(b+2)
            -L*(L-r)*(r*(b+2)+E)*A*B*C*D)
    ok=center.report('midpoint') and ok
    return ok
if __name__=='__main__':
    assert check()
