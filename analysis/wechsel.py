"""Taylor coefficients of optimal two-arm rewards through degree two.
Run with standard Python 3, without -O. All checks use exact fractions.
"""
from functools import lru_cache
from fractions import Fraction as Q


def moments(p,n):
    """Strictly positive prefixes, including the first return to zero separately."""
    strict = {0:Q(1)}
    v, m, g = [Q(1)], [Q(0)], [Q(0)]
    for i in range(1,n+1):
        flows={}
        for k,r in strict.items():
            for j,u in ((k,r*(1-p)),(k+1,r*p)):
                flows[j]=flows.get(j,Q(0))+u
        g.append(flows.get(i*p,Q(0)))
        strict={j:u for j,u in flows.items() if j>i*p}
        v.append(sum(strict.values()))
        m.append(sum((j-i*p)*u for j,u in strict.items()))
    conv=lambda a,b: [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(n+1)]
    return conv(m,v),conv(v,v),g


def tangent(cc,n,d,v,z):
    kap,den,g=cc
    @lru_cache(None)
    def visit(h,r):
        delta=d+r
        w=v-r*z
        return (delta*kap[h]-w*den[h] +
          sum(g[j]*(max(0,visit(h-j,r-j))+min(0,visit(h-j,r+j)))
              for j in range(1,h+1) if g[j]))
    out=visit(n,0)
    visit.cache_clear()
    return out


def bellman(p,n,d,v,z):
    """Series for full total reward for means p+ze, p+ze+ve² and masses 1/e-d,1/e."""
    @lru_cache(None)
    def pair(i,k,j,l):
        if i+j==n+1:
            return ((Q(0),Q(0)),)*2

        def value(a,b,good,bad):
            u,w=max(good),max(bad)
            return (a+p*u[0]+(1-p)*w[0],
                    b+p*u[1]+(1-p)*w[1]+a*(u[0]-w[0]))
        x,y=k-i*p,l-j*p
        return (value(z+x,(d-i)*x-i*z,pair(i+1,k+1,j,l),pair(i+1,k,j,l)),
                value(z+y,v-j*(z+y),pair(i,k,j+1,l+1),pair(i,k,j+1,l)))
    a,b=pair(0,0,0,0)
    pair.cache_clear()
    assert a[0]==b[0]
    return a[1]-b[1]


def verify():
    count=0
    for p in (Q(1,2),Q(1,3),Q(2,3),Q(3,5),Q(1,4),Q(4,5),Q(17,29)):
        cc=moments(p,10)
        for n in range(0,11):
            for d,v,z in ((1,1,1),(3,1,-1),(7,3,7),(0,1,-1),
                          (Q(-9,2),Q(1,5),Q(-1,4)),
                          (Q(29,3),Q(4,3),Q(1,3)),(2,0,0),
                          (Q(1,11),Q(1,7),Q(-1,3))):
                w=bellman(p,n,d,v,z)
                a=tangent(cc,n,d,v,z)
                assert a==w,(p,n,d,v,z,a,w)
                count+=1
    print(count,'exact comparisons of total reward and first-return recursion')


def plans(g,n):
    def go(t,u):
        if t==n+1:
            yield u
            return
        w=sum(u[t-j]*g[j] for j in range(1,t+1))
        yield from go(t+1,u+[Q(0)])
        if w: yield from go(t+1,u+[w])
    yield from go(1,[Q(1)])


def min_root(cc,n,d,z):
    k,D,g=cc
    def ratio(u):
        a=sum(u[j]*((d+j)*k[n-j]+j*z*D[n-j]) for j in range(n+1))
        b=sum(u[j]*D[n-j] for j in range(n+1))
        return a/b
    return min(ratio(u) for u in plans(g,n))


def finite(p,n,d,v,z,t):
    """Ordinary exact exchange, with no Taylor truncation."""
    x,y=p+z/t,p+z/t+v/(t*t)
    assert 0<x<1 and 0<y<1 and t>d
    @lru_cache(None)
    def gap(i,k,j,l):
        a=((t-d)*x+k)/(t-d+i)
        b=(t*y+l)/(t+j)
        if i+j==n: return a-b
        return (a*max(gap(i+1,k+1,j,l),0)+(1-a)*max(gap(i+1,k,j,l),0)
                +b*min(gap(i,k,j+1,l+1),0)+(1-b)*min(gap(i,k,j+1,l),0))
    out=gap(0,0,0,0)
    gap.cache_clear()
    return out


def thresholds():
    count=pairs=0
    for p in (Q(1,2),Q(1,3),Q(2,3),Q(3,5),Q(1,4),Q(4,5),Q(17,29)):
        cc=moments(p,14)
        k,D,g=cc
        for d in (Q(1,10**18), Q(3,2), Q(7), Q(150)):
            for z in (Q(0),d/8,d/4,d*3):
                prev=Q(0)
                for n in range(1,15):
                    w=min_root(cc,n,d,z)
                    assert 0<=prev<w<=d*k[n]/D[n]
                    assert tangent(cc,n,d,w,z)==0
                    if p==Q(1,2) and n==2:
                        assert w==min(d/2,3*d/8+z/2)
                    count+=1
                    if n<=7 and d!=150 and z in (0,d/4):
                        mid=(w+prev)/2
                        t=Q(10**7)
                        assert finite(p,n-1,d,mid,z,t)<0<finite(p,n,d,mid,z,t)
                        pairs+=1
                    prev=w
    print(count,'exact minimum roots and',pairs,'finite reversals in the predicted direction')


def popawala():
    # Popawala, PROOF.md, Horizon monotonicity. n counts pulls AFTER the first.
    p,s,t=Q(2637,10000),Q(59,40),Q(63,40)
    v=(Q(120915,440228)-p)*t*t
    out=[finite(p,n,t-s,v,Q(0),t) for n in (14,15,16,17)]
    assert out[0]<0<out[1] and out[2]<0<out[3]
    print('Known small-mass reversal, signs verified exactly:',[round(float(a),9) for a in out])


if __name__=="__main__":
    verify()
    thresholds()
    popawala()
