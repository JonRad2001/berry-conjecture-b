"""Independent exact tests for FesterHorizont.md and Profil.md.

Bellman uses expected *total* reward, without the exchange recursion.
The tangent test keeps the coefficients through e^2 for e=1/t.
Ordinary rational evaluations are separate. No simulations are used.
Run with Python 3.10+ without -O.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb

def coeffs(p, n):
    """Enumerate walks by endpoint, separately for strict/weak prefixes."""
    strict = weak = {0: Q(1)}
    v, m, h = [Q(1)], [Q(0)], [Q(1)]
    for i in range(1, n+1):
        def extend(states, ge):
            new = {}
            for k, wt in states.items():
                for j, r in ((k, 1-p), (k+1, p)):
                    if j > i*p or (ge and j == i*p):
                        new[j] = new.get(j, Q(0)) + r*wt
            return new
        strict, weak = extend(strict, False), extend(weak, True)
        v.append(sum(strict.values()))
        m.append(sum((k-i*p)*wt for k, wt in strict.items()))
        h.append(weak.get(i*p, Q(0)))
    # kap[k] is the original kappa_(k+1) with k+1 total pulls.
    kap = [sum(m[a]*v[k-a] for a in range(k+1)) for k in range(n+1)]
    for k in range(n):
        assert kap[k+1]-kap[k] >= p*(1-p)*v[k] > 0
    return kap, h

def formula(kap, h, n, d):
    return sum(h[j]*max(0,d-j)*kap[n-j] for j in range(n))/d

def bellman(p, n, d, t=None):
    """Exact total reward, or coefficient pairs after subtracting known mean."""
    @lru_cache(None)
    def pair(i,k,j,l):
        if i+j==n+1:
            zero = Q(0) if t else (Q(0), Q(0))
            return zero, zero

        def value(raw, r, good, bad):
            u,v = max(good), max(bad)
            if t:
                z = p + raw/(t-r)
                return z*(1+u)+(1-z)*v
            # The next predictive probability is p + raw*e + r*raw*e^2 + ...
            # The common constant in both children is (n-i-j)*p.
            return (raw+p*u[0]+(1-p)*v[0],
                    r*raw+p*u[1]+(1-p)*v[1]+raw*(u[0]-v[0]))

        return (value(k-i*p, d-i, pair(i+1,k+1,j,l), pair(i+1,k,j,l)),
                value(l-j*p, -j, pair(i,k,j+1,l+1), pair(i,k,j+1,l)))
    a,b = pair(0,0,0,0)
    pair.cache_clear()
    if t:
        return (a-b)*t*(t-d)/d
    assert a[0]==b[0]
    return (a[1]-b[1])/d

def reflection(p, n):
    """Independent finite first-passage check, using the original stopping lead."""
    from itertools import product
    law = {}
    loss = {}
    for w in product((0,1), repeat=n):
        mass = p**sum(w)*(1-p)**(n-sum(w))
        t, x = n+1, Q(0)
        for i,z in enumerate(w, 1):
            x += z-p
            if x<=0:
                t=i
                loss[t]=loss.get(t,0)-mass*x
                break
        law[t]=law.get(t,0)+mass
    return sum(v*prob*min(j,n+1-i)
               for i,v in loss.items() for j,prob in law.items())

def blocks(p, n, s):
    strict = weak = {0: Q(1)}
    v, d, h = [Q(1)], [Q(0)], [Q(1)]
    for i in range(1, n+1):
        def extend(states, ge):
            new = {}
            for k, wt in states.items():
                x = (p*s+k)/(s+i-1)
                for j, r in ((k, 1-x), (k+1, x)):
                    if j > i*p or (ge and j == i*p):
                        new[j] = new.get(j, Q(0)) + r*wt
            return new
        strict, weak = extend(strict, False), extend(weak, True)
        v.append(sum(strict.values()))
        d.append(sum((k-i*p)*wt for k, wt in strict.items())/(s+i))
        h.append(weak.get(i*p, Q(0)))
    return v, d, h

def convolution(p,n,t,d):
    s=t-d
    v1,d1,h=blocks(p,n,s)
    v2,d2,_=blocks(p,n,t)
    ans=Q(0)
    for j in range(n):
        if j>=d or not h[j]:
            continue
        v,lead,_=blocks(p,n-j,s+j) if j else (v1,d1,h)
        ans+=h[j]*sum(lead[a]*v2[n-j-a]-v[a]*d2[n-j-a]
                      for a in range(n-j+1))
    return ans*t*s/d

def run():
    assert __debug__, "Use Python without -O."
    tangent = finite = stop = catalan = 0
    means = [Q(1,2),Q(1,3),Q(2,3),Q(1,5),Q(3,5),Q(3,7),
             Q(4999,10000),Q(5001,10000)]
    for p in means:
        k,h = coeffs(p,10)
        for n in range(1,11):
            assert k[n]==reflection(p,n)
            stop+=1
            cases = [Q(1,10**18), Q(1), Q(2), Q(5,2), Q(n), Q(n+5)]
            if p==Q(1,2):
                cases += [Q(2)-Q(1,10**12),Q(2)+Q(1,10**12),Q(50)]
            for d in sorted(set(cases)):
                target = formula(k,h,n,d)
                actual = bellman(p,n,d)
                assert actual==target and actual>0,(p,n,d,actual,target)
                tangent += 1
                if n<=5 and d in (1,Q(5,2),n+5):
                    a,b = (bellman(p,n,d,Q(t)) for t in (10**6,10**10))
                    assert a == convolution(p,n,Q(10**6),d)
                    assert b == convolution(p,n,Q(10**10),d)
                    assert abs(b-target) < Q(1,10**6)
                    assert abs(a-target)<Q(1,1000)
                    finite += 2
    for q in range(2,10):
        for p in {Q(1,q),1-Q(1,q)}:
            _,h = coeffs(p,10*q)
            for i,prob in enumerate(h):
                a = i//q
                expected = (Q(comb(i,a), i-a+1)*Q(1,q)**a*(1-Q(1,q))**(i-a)
                            if i%q==0 else Q(0))
                assert prob==expected
                catalan += 1
    k,h = coeffs(Q(1,2),3)
    vals=[formula(k,h,3,Q(d)) for d in [1,2,3,50]]
    assert vals==[Q(7,16),Q(7,16),Q(11,24),Q(199,400)]
    print("Exact four-pull coefficients:", *(str(x) for x in vals))
    print("Independent Bellman series:",tangent)
    print("Bellman vs exact one-stack convolution:",finite)
    print("Original first-passage formula:",stop)
    print("Lattice return probabilities:",catalan)

if __name__=="__main__":
    run()
