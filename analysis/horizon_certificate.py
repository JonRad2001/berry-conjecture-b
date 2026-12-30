"""Exact coefficient certificate for 'One more pull in a Bernoulli bandit'.
Python 3.8+ standard library only. Run python horizon_certificate.py.
All polynomial coefficients, substitutions and tests use integers.
"""
from math import comb


class Poly(dict):
    """Sparse polynomials in beta and eta. Keys are exponent pairs."""
    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly({(0, 0): x})

    def __add__(self, x):
        out = Poly(self)
        for key, v in self.lift(x).items():
            out[key] = out.get(key, 0) + v
            if out[key] == 0:
                del out[key]
        return out

    def __mul__(self, x):
        out = Poly()
        for (i, j), v in self.items():
            for (p, q), w in self.lift(x).items():
                key = i + p, j + q
                out[key] = out.get(key, 0) + v*w
        return Poly({key: v for key, v in out.items() if v})

    __radd__ = __add__
    __rmul__ = __mul__

    def __sub__(self, x):
        return self + (-1)*x

    def __rsub__(self, x):
        return x + (-1)*self


B, E = Poly({(1, 0): 1}), Poly({(0, 1): 1})
p, q = 15*B + 7 + 4*E, 15*B + 8 - 4*E
a0 = 2*(3*B + 1 + E)*p - 5*(1 + E)*(1 - 2*E)
c0 = 2*(3*B + 2 - E)*q - 5*(1 + E)*(1 - 2*E)
L = 2*E*a0 + 6*(1 - E)*B*p
N = (1 - E)*(2*a0 - 6*B*p)
A = 2*B*N + (1 + B)*L

p0, q0 = c0 - 3*(1 - E)*q, (1 - E)*c0
TN = 3*(1 - E)*(2*q0 - p0) + 2*(1 - E*E)*p0
TD = 6*(2*q0 - p0)
P1 = TD*L*(A + N)*(A + (1 + E)*N) - TN*N*A*(A + (1 + 2*E)*N)
P2 = 2*(1 - 2*E)*L*(A + (1 - 2*E)*N)*(A + (1 - E)*N) - N*A*(A + N)


def small(m, K):
    def specialize(poly):
        # m^3 poly(beta, 1/m)
        out = Poly()
        for (i, j), v in poly.items():
            if j > 3:
                raise ArithmeticError("Unexpected eta degree")
            out += Poly({(i, 0): v*m**(3-j)})
        return out

    l, n = specialize(L), specialize(N)
    a = m*B*n + (K - 1)*(B*n + (1 + B)*l)
    num, den = Poly(), Poly.lift(1)
    for r in range(1, K+1):
        z = a + (m+K-r-2)*n
        u, v = r*a*(z + 2*n), z*(z + n)
        for i in range(r, m):
            u, v = u*(m*B + i), v*((m-1)*B + i)
        if m == 3 and r == 1:
            u, v = 8*u, 9*v
        num, den = num*v + den*u, den*v
    return m*(K-1)*l*den - n*num


def basis(deg, a, b, c, d):
    # Row h contains coefficients of (a+bX)^h (c+dX)^(deg-h).
    rows = []
    for h in range(deg+1):
        row = [0]*(deg+1)
        for i in range(h+1):
            u = comb(h, i)*a**(h-i)*b**i
            for j in range(deg-h+1):
                row[i+j] += u*comb(deg-h, j)*c**(deg-h-j)*d**j
        rows.append(row)
    return rows


def check(label, poly, k, cells, degrees, zeros):
    a, b = map(max, zip(*poly))
    if (a, b) != degrees:
        raise ArithmeticError((label, "degree", a, b))
    count = 0
    for i, j, n in cells:
        X = basis(a, i, i+1, n-i, n-i-1)
        Y = basis(b, j, j+1, n*k, n*k)
        out = [[0]*(b+1) for _ in range(a+1)]
        for (p, q), w in poly.items():
            for r, u in enumerate(X[p]):
                for h, v in enumerate(Y[q]):
                    out[r][h] += w*u*v
        if min(map(min, out)) < 0:
            raise ArithmeticError((label, "negative coefficient", i, j, n))
        count += sum(row.count(0) for row in out)
    if count != zeros:
        raise ArithmeticError((label, "zero count", count))
    number = (a+1)*(b+1)*len(cells)
    print(label, degrees, len(cells), number, count)
    return number


def main():
    whole = [(0, 0, 1)]
    # Split the upper left square four times, retaining the final corner.
    cells = [(i, n-h, n) for n in (2, 4, 8, 16)
             for i, h in ((1, 1), (1, 2), (0, 2))] + [(0, 15, 16)]
    print("case  degrees  cells  coefficients  zeros")
    total = check("I", P1, 3, whole, (10, 14), 1)
    total += check("II", P2, 8, cells, (8, 12), 1)
    degrees = [(17,), (19, 26), (21, 29, 36), (23, 32, 40, 47),
               (25, 35, 44, 52, 59)]
    for m in range(3, 8):
        cells = [(i, 0, 4) for i in range(4)] if m == 3 else whole
        for K in range(2, m):
            deg = degrees[m-3][K-2]
            total += check(f"III({m},{K})", small(m, K), 1, cells, (deg, 0), 0)
    print("Verified", total, "nonnegative integer coefficients.")


if __name__ == "__main__":
    main()
