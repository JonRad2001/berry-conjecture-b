"""Exact interval proof of the scalar lemma in PROOF.md. Only Python's standard library.

All endpoints and all arithmetic are rational. sqrt_up rounds *outward* by an
integer square-root comparison. The only possible outcomes are a certified
cover of the closed 4-dimensional domain or a raised exception. Unresolved
boxes (including one reaching the depth cap) are never accepted.
"""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt


def sqrt_up(q):
    if q < 0:
        raise ArithmeticError("negative upper radicand")
    b = 2 ** 32
    n = isqrt(q.numerator * b * b // q.denominator)
    u = Q(n + 1, b)
    if u * u < q:
        raise ArithmeticError("invalid upper square root")
    return u


def phi_up(d, v):
    return (d + sqrt_up(d * d + v)) / 2


def bound(box):
    # Lower and upper endpoints in each coordinate.
    (a, A), (p, P), (j, J), (k, K) = box
    if j + 2*p > 2 or J <= p:
        return "empty"
    P = min(P, J, (2-j)/2)
    j = max(j, p)
    R0, R1 = 1+2*a*p, 1+2*A*P
    f0, f1 = 1+a*k/R1, 1+A*K/R0
    C0, C1 = (1+a*p)*f0, (1+A*P)*f1
    # Uniform upper bound on M. The second follows from c-a >= eta.
    M = min(2-j-2*p, 1-2*p+K*(1+A*J)/R0)
    if M < 0:
        return "empty"
    g0, g1 = R0/(1+A*(J+P)), min(Q(1), R1/(1+a*(j+p)))
    d0, d1 = k+2*p, K+2*P
    y0, y1 = p*f0, P*f1
    if y0 >= 1:
        return "empty"
    D0, D1 = d0+(1-min(y1,Q(1)))*g0, d1+(1-y0)*g1
    w0, yplus0 = p*(1+a)/R1, p*(1+a*D0)/R1
    if max(w0, yplus0) >= 1:
        return "empty"

    # H -> H/(z+bH) increases on H >= 0 for z>0, b>=0.
    VB = (1-w0)*(1+A)*M/(R0+a*M)
    B1 = phi_up(1-d0, VB)
    E = max(Q(0), M-p)
    shift1 = A*E/(4*R0+2*A*E)
    VX = E*(1+A*D1)/(2*R0+a*E/2)
    WX = phi_up(1-D0+shift1, VX)
    F0 = D0-P/(1+a*p)-M*WX/(1+a*p)
    if C0*max(Q(0), F0) > B1:
        return "inconsistent"

    VT = (1-yplus0)*g1*g1*(1+A*D1)*M/(R0+a*M*g0)
    lambda0 = p*(1+2*a)/(1+A*P)
    T1 = phi_up(D1-2-lambda0, VT)
    cost = C1*T1
    VZ = E*(1+2*A)/(2*R0+a*E/2)
    WZ = phi_up(D1-2+shift1, VZ)
    A0 = max(Q(0), 2-d1-M*f1*WZ)
    if (1+a)*A0-B1 >= cost or a*A0 >= cost:
        return "direct"

    # If the desired comparison were false, B would have to be at least b0.
    b0 = max(Q(0), C0*max(Q(0), F0), (1+a)*A0-cost)
    if b0 > B1:
        return "inconsistent"
    if a*b0 >= cost:
        return "prior"
    # Cross-multiply to cover a vanishing second moment as well. If it is
    # zero, B=0 and the earlier direct check already suffices whenever A0>0
    # gives enough. For the final test require a strictly positive upper bound.
    moment = VB + max((1-d0)**2, (1-d1)**2)
    if moment > 0 and (1+a)*R0*b0*b0 >= (cost-a*b0)*moment*(R1+A*M):
        return "survival"
    return None


def verify():
    limits = (Q(1), Q(2, 5), Q(2), Q(3))
    root = tuple((Q(0), u) for u in limits)
    stack = [(root, 0)]
    counts = Counter()
    deepest = 0
    while stack:
        box, depth = stack.pop()
        deepest = max(deepest, depth)
        rule = bound(box)
        if rule is not None:
            counts[rule] += 1
            continue
        if depth >= 80:
            raise RuntimeError(f"unresolved box {box!r}")
        i = max(range(4), key=lambda i: (box[i][1]-box[i][0])*(10,30,10,13)[i])
        lo, hi = box[i]
        mid = (lo + hi) / 2
        for cell in ((lo, mid), (mid, hi)):
            stack.append((box[:i] + (cell,) + box[i+1:], depth+1))
    print("Covered every point of [0,1] x [0,2/5] x [0,2] x [0,3]")
    print("Certified leaves", sum(counts.values()), "maximum depth", deepest)
    for k in sorted(counts):
        print(k, counts[k])


if __name__ == "__main__":
    verify()
