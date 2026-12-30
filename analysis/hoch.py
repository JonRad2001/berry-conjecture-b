"""Exact fraction tests for HoheMittel.md and the shifted failure budget.
The score and final comparisons follow FourFailures.md.
"""
from fractions import Fraction as Q
from functools import cache
from math import floor, prod

def gaps(a, b, c, d, h):
    @cache
    def values(a, b, c, d, h):
        if h == 0:
            return Q(0), Q(0)
        u, v = a / (a + b), c / (c + d)
        return (u * (1 + max(values(a + 1, b, c, d, h - 1)))
                + (1 - u) * max(values(a, b + 1, c, d, h - 1)),
                v * (1 + max(values(a, b, c + 1, d, h - 1)))
                + (1 - v) * max(values(a, b, c, d + 1, h - 1)))

    @cache
    def difference(a, b, c, d, h):
        u, v = a / (a + b), c / (c + d)
        if h == 1:
            return u - v
        return (u * max(0, difference(a + 1, b, c, d, h - 1))
                + (1 - u) * max(0, difference(a, b + 1, c, d, h - 1))
                + v * min(0, difference(a, b, c + 1, d, h - 1))
                + (1 - v) * min(0, difference(a, b, c, d + 1, h - 1)))

    x, y = values(a, b, c, d, h)
    z = difference(a, b, c, d, h)
    assert x - y == z
    values.cache_clear()
    difference.cache_clear()
    return z


def score(n,p,s,t):
    q=1-p
    assert 4+floor(q*(t-s))>=q*(n-1) and s<t
    @cache
    def both(i,x,j,y):
        if i+j==n:
            return Q(1),Q(1)
        z=(p*s+x)/(s+i)
        w=(p*t+y)/(t+j)
        a,b=both(i+1,x,j,y)
        d,c=both(i,x,j+1,y)
        return (z*both(i+1,x+1,j,y)[0]+(1-z)*max(0,a-b),
                w*both(i,x,j+1,y+1)[1]+(1-w)*max(0,c-d))
    l,r=both(0,0,0,0)
    assert l>r
    both.cache_clear()
    g=gaps(p*s,q*s,p*t,q*t,n)
    assert g>0
    return float(g),float(l-r)


def budget():
    checked=0
    for q in (Q(2,3),Q(1,2),Q(3,8),Q(2,7),Q(1,4),Q(2,9),Q(1,5),Q(1,7),Q(3,25)):
        for gamma in (Q(1,3),Q(99,100),Q(1),Q(5,2),Q(3),Q(19,5)):
            k=floor(gamma)
            n=floor((4+k)/q)+1
            for i in range(1,n):
                F=floor(i*q)+1
                for j in range(n-i):
                    h=n-i-j
                    f=floor(j*q)
                    if f<=gamma+F:
                        assert (h-1)*q<=4+floor(gamma+F-f)
                    elif q*j>f and q*(i+h-1)>F:
                        assert F==1 and f==k+2
                        assert q*(n-j-1)<2
                        if h-1>2*(j-f*i):
                            assert q<Q(1,3)
                    checked+=1
    return checked


def cost():
    count=pairs=0
    for e in (Q(301,100),Q(7,2),Q(4),Q(9,2),Q(6),Q(17,2),Q(10),Q(17)):
        q=1/e
        for b in (Q(1,4),Q(1),Q(2),Q(4),Q(9,2),Q(20),Q(70)):
            for a in (b/2,b-Q(1,10)):
                f=2+floor(b-a)
                z=b+f
                for u in range(floor(e)+2,floor(2*e)+2):
                    L=q*(u-1)
                    beta=min((L-1)/(2*(b+1)),2-L)*Q(99,100)
                    if beta<=0:
                        continue
                    A,Y=(e*a,a),(e*(z+beta),z)
                    p=1-q
                    for d,cap in enumerate((Q(14,15),Q(119,120))):
                        assert beta*(b+L+q-d)/(p*(L-d))*(1+q/(b+2))<=cap
                    M=(2*L-q)/3
                    w=b+1
                    bound=L*(L-q)/((p*w+M)*(w+M))-2*(L-1)/((w+1)*(w+L))
                    assert bound>L*(L-1)/(2*p*w*(w+1+L))*(1+q/(w+1))
                    def P(m,X):
                        t,c=X
                        return prod((1-c/(t+i) for i in range(m)),start=Q(1))
                    def pi(r,X):
                        return P(r-1,X)-P(r,X)
                    def after(r,X):
                        return X[0]+r,X[1]+1
                    assert P(u,A)>P(u,Y)
                    excess=P(u,A)-P(u,Y)
                    for r in range(1,u):
                        m=u-r
                        y=after(r,Y)
                        loss=pi(r,Y)*max(0,P(m,y)-P(m,A))
                        if r<=e:
                            assert not loss
                        if r>e:
                            gain=pi(r,A)*max(0,P(m,after(r,A))-P(m,Y))
                            assert pi(r,Y)*P(m,A)>=pi(r,A)*P(m,Y)
                            excess+=gain
                            pairs+=1
                        excess-=loss
                    assert excess>=0
                    C=u-floor(e)-1
                    assert P(u,A)+C*pi(u,A)>P(u,Y)+C*pi(u,Y)
                    count+=1
    return count,pairs


if __name__=="__main__":
    print('projection checks',budget())
    print('cost cases, mixed products',*cost())
    for n,p,s,t in [(18,Q(12,17),Q(1),Q(5)),(21,Q(3,4),Q(1),Q(5)),(22,Q(13,17),Q(3,2),Q(6))]:
        print('N p s t',n,p,s,t,'gaps',*score(n,p,s,t))
