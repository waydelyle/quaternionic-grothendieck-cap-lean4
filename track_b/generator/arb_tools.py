"""Shared rigorous flint.arb tools for Track B certificate generation.  No unproved error constants live here or in any caller.

arb_gaussian_tail(k, R):  upper bound of int_R^oo r^k e^{-r^2/2} dr, k >= 0 integer, R > 0.
  Proof (integration by parts, exact):  T_k = R^{k-1} e^{-R^2/2} + (k-1) T_{k-2},  T_1 = e^{-R^2/2},
  T_0 = sqrt(pi/2) erfc(R/sqrt 2).  All coefficients are nonnegative, so the recursion is an identity evaluated in ball arithmetic.
cell_moments(edges, kmax): exact ball values of int_{e_i}^{e_{i+1}} x^k e^{-x^2/2} dx, the outer edges may be -oo, +oo."""
from fractions import Fraction as F
from flint import arb, arb_mat, fmpq, ctx

def Q(v):
    v = F(v); return arb(fmpq(v.numerator, v.denominator))

def rat(x, den=10**10):
    return F(float(x)).limit_denominator(den)

def arb_gaussian_tail(k, R):
    R = R if isinstance(R, arb) else Q(R)
    assert k >= 0 and R > 0
    e = (-R*R/2).exp()
    if k == 0: return (arb.pi()/2).sqrt()*(R/arb(2).sqrt()).erfc()
    if k == 1: return e
    return R**(k-1)*e+(k-1)*arb_gaussian_tail(k-2, R)

def poly_tail(coeffs, R):
    """upper bound of int_R^oo |sum_k c_k r^k| e^{-r^2/2} dr"""
    return sum((abs(c)*arb_gaussian_tail(k, R) for k, c in enumerate(coeffs)), arb(0))

def ball(tail):
    """enclosure [-tail, tail] of a quantity whose modulus is at most tail"""
    return arb(0, tail.upper())

def cell_moments(edges, kmax):
    """edges: list of Fractions, or None at either end for -oo / +oo.  returns arb_mat (kmax+1) x cells."""
    n = len(edges)-1; s2 = arb(2).sqrt(); c = (arb.pi()/2).sqrt()
    E = []; G = []
    for x in edges:
        if x is None: E.append(None); G.append(None)
        else: a = Q(x); E.append(a); G.append((-a*a/2).exp())
    M = arb_mat(kmax+1, n)
    for i in range(n):
        lo, hi = E[i], E[i+1]
        # k = 0 through erfc on the side that avoids cancellation
        if lo is None: m0 = c*(-(hi/s2)).erfc()
        elif hi is None: m0 = c*(lo/s2).erfc()
        elif edges[i] >= 0: m0 = c*((lo/s2).erfc()-(hi/s2).erfc())
        else: m0 = c*((-(hi/s2)).erfc()-(-(lo/s2)).erfc())
        M[0, i] = m0
        b = lambda k, x, g: arb(0) if x is None else (x**k*g if k else g)
        if kmax >= 1: M[1, i] = b(0, lo, G[i])-b(0, hi, G[i+1])
        for k in range(2, kmax+1):
            M[k, i] = b(k-1, lo, G[i])-b(k-1, hi, G[i+1])+(k-1)*M[k-2, i]
    return M

def is_pd(A):
    """rigorous positive definiteness of a symmetric arb matrix (list of lists): all LDL^T pivots > 0"""
    n = len(A); A = [list(r) for r in A]
    for k in range(n):
        if not A[k][k] > 0: return False
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            for j in range(k+1, n): A[i][j] = A[i][j]-f*A[k][j]
    return True

def bern_nonneg(c, lo, hi, depth=14):
    """rigorous: polynomial sum c_i s^i >= 0 on [lo,hi] (arb coefficients, Fraction endpoints), Bernstein + bisection"""
    from math import comb
    n = len(c)-1; L = Q(lo); H = Q(F(hi)-F(lo)); q = [arb(0)]*(n+1)
    for i in range(n+1):
        for j in range(i+1): q[j] = q[j]+c[i]*comb(i, j)*(L**(i-j) if i > j else 1)*(H**j if j else 1)
    b = [sum((q[j]*Q(F(comb(i, j), comb(n, j))) for j in range(i+1)), arb(0)) for i in range(n+1)]
    if all(x >= 0 for x in b): return True
    if depth == 0 or b[0] < 0 or b[-1] < 0: return False
    mid = (F(lo)+F(hi))/2
    return bern_nonneg(c, lo, mid, depth-1) and bern_nonneg(c, mid, hi, depth-1)

def halfline_nonneg(c, lo, hi=F(40)):
    """polynomial >= 0 on [lo, oo): bisection on [lo,hi], then all Taylor coefficients at hi are >= 0"""
    from math import comb
    n = len(c)-1; H = Q(hi)
    for j in range(n+1):
        if not sum((c[i]*comb(i, j)*(H**(i-j) if i > j else 1) for i in range(j, n+1)), arb(0)) >= 0: return False
    return bern_nonneg(c, lo, hi, 24)

if __name__ == '__main__':
    ctx.prec = 100
    from flint import acb
    for k in (0, 1, 5, 12):
        t = arb_gaussian_tail(k, 6); v = acb.integral(lambda z, a: z**k*(-z*z/2).exp(), 6, 40).real
        print(k, t.str(12), v.str(12), 'overlap', t.overlaps(v+ball(arb_gaussian_tail(k, 40))))
    M = cell_moments([None, F(-1), F(0), F(2), None], 6)
    for k in range(7): print(k, sum((M[k, i] for i in range(4)), arb(0)).str(15))
