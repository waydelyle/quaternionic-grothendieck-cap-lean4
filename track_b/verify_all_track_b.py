#!/usr/bin/env python3
"""Standalone verifier of all Track B theorems.  Statements and proofs: TRACK_B_THEOREMS.md (section numbers below refer to it).

  Theorem A   K_G^H      >= 1.2106                      data/KGH.json        Sections 4-5
  Theorem B   K_G(3->2)  >= 1.1142                      data/K32.json        Section 6
  Theorem C   K_G(4->2)  >= 1.164                       data/K42.json        Section 6
  Theorem 4   K_G^H >= K_G(inf->4) >= 640/(171 pi)      none (exact)         Section 7
  Theorem 5   nine real bounds K_G(d->n)                data/theorem5.json   Section 8
  Theorem 6   K_G^H >= 1.20081536, and 64/(17 pi)       data/theorem6.json   Section 9
  Lemma P5    price of a positive degree 5 term         none (exact)         Section 10

Trust: python-flint ball arithmetic (arb/acb), fractions.Fraction, this file.  The JSON files are UNTRUSTED proposals: every number in them is
converted exactly to a rational (JSON floats are read as exact dyadic rationals) and every inequality is re-proved here.  numpy only evaluates
trial weights in floating point; the proofs hold for ANY positive weights, and the rounded values are then used exactly.
A comparison of balls is True only if it holds for all points of the balls, and a NaN ball fails every comparison, so precision loss can only reject.
Imports nothing from other folders.   usage: verify_all_track_b.py [-j N] [positive | controls]      exit code 0 iff everything is as expected"""
import sys, os, json, time, copy
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
from flint import arb, acb, arb_mat, fmpq, ctx
HERE = os.path.dirname(os.path.abspath(__file__))
@lru_cache(None)
def load(name): return json.load(open(os.path.join(HERE, 'data', name)))
class Reject(Exception): pass
def need(cond, why):
    """every accepted step goes through this function; it works also under python -O"""
    if not bool(cond): raise Reject(why)

# =====================================================================================================================  common tools
def Q(v): v = F(v); return arb(fmpq(v.numerator, v.denominator))
def fl(x): return arb(float(x))                                     # exact dyadic value of a float
def dfact(n): return 1 if n <= 0 else n*dfact(n-2)                  # double factorial, (-1)!! = 0!! = 1
def low(x): return float(x.lower())                                 # reporting only
def is_pd(A):
    """symmetric arb matrix (list of rows): True only if every symmetric matrix in the enclosure is positive definite (all LDL^T pivots > 0)"""
    n = len(A); A = [list(r) for r in A]
    for k in range(n):
        if not A[k][k] > 0: return False
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            for j in range(k+1, n): A[i][j] = A[i][j]-f*A[k][j]
    return True
def is_pd_exact(A):
    """the same over the rationals"""
    n = len(A); A = [[F(x) for x in r] for r in A]
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)): return False
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            for j in range(k+1, n): A[i][j] -= f*A[k][j]
    return True
def bern_nonneg(c, lo, hi, depth=24):
    """sum c_i s^i >= 0 on [lo,hi]: all Bernstein coefficients are >= 0, after bisection.  Returns a lower bound of the minimum, or None."""
    n = len(c)-1; L = Q(lo); H = Q(F(hi)-F(lo)); q = []
    for j in range(n+1):                                            # polynomial in y, s = lo + (hi-lo) y
        t = arb(0); lp = arb(1)
        for i in range(j, n+1): t = t+c[i]*comb(i, j)*lp; lp = lp*L
        q.append(t)
    hp = arb(1)
    for j in range(n+1): q[j] = q[j]*hp; hp = hp*H
    b = [sum((q[j]*Q(F(comb(i, j), comb(n, j))) for j in range(i+1)), arb(0)) for i in range(n+1)]
    if all(x >= 0 for x in b): return min(low(x) for x in b)
    if depth == 0 or b[0] < 0 or b[-1] < 0: return None
    m = (F(lo)+F(hi))/2; u = bern_nonneg(c, lo, m, depth-1)
    if u is None: return None
    v = bern_nonneg(c, m, hi, depth-1); return None if v is None else min(u, v)
def halfline_nonneg(c, lo):
    """polynomial >= 0 on [lo,oo): bisection on [lo,far], and all Taylor coefficients at far = max(100, 2 lo) are >= 0"""
    far = max(F(100), 2*F(lo)); n = len(c)-1
    for j in range(n+1):
        t = arb(0); lp = arb(1)
        for i in range(j, n+1): t = t+c[i]*comb(i, j)*lp; lp = lp*Q(far)
        if not t >= 0: return False
    return bern_nonneg(c, lo, far) is not None
def rect_cover(rects, inside, what):
    """The union of closed rectangles [x0,x1]x[y0,y1] covers a closed region that is the closure of its interior, if every open cell of the grid
    spanned by all their edges that may meet the interior lies in one of them (a finite union of closed sets is closed).
    inside(x0,x1,y0,y1) must return True whenever the open cell meets the interior."""
    xs = sorted({z for r in rects for z in r[:2]}); ys = sorted({z for r in rects for z in r[2:]})
    for a, b in zip(xs[:-1], xs[1:]):
        for c, d in zip(ys[:-1], ys[1:]):
            if inside(a, b, c, d): need(any(r[0] <= a and b <= r[1] and r[2] <= c and d <= r[3] for r in rects), 'domain gap: %s, open cell (%s,%s)x(%s,%s) uncovered' % (what, a, b, c, d))
    return xs[0], xs[-1], ys[0], ys[-1]
def gauss_tail(k, R):
    """int_R^oo r^k exp(-r^2/2) dr, by parts: T_k = R^(k-1) exp(-R^2/2) + (k-1) T_(k-2), T_1 = exp(-R^2/2), T_0 = sqrt(pi/2) erfc(R/sqrt 2)"""
    if k == 0: return (arb.pi()/2).sqrt()*(R/arb(2).sqrt()).erfc()
    e = (-R*R/2).exp(); return e if k == 1 else R**(k-1)*e+(k-1)*gauss_tail(k-2, R)
def ball(t): need(t >= 0 and t.is_finite(), 'tail not finite'); return arb(0, t.upper())
# polynomials in several variables: {exponent tuple: Fraction}
def pmul(p, q):
    o = {}
    for k, u in p.items():
        for l, v in q.items(): m = tuple(map(sum, zip(k, l))); o[m] = o.get(m, 0)+u*v
    return {k: v for k, v in o.items() if not (isinstance(v, F) and v == 0)}
def padd(*ts):
    """padd((c1,p1),(c2,p2),...) = c1 p1 + c2 p2 + ..."""
    o = {}
    for c, p in ts:
        for k, v in p.items(): o[k] = o.get(k, 0)+c*v
    return {k: v for k, v in o.items() if not (isinstance(v, F) and v == 0)}

# =====================================================================================================================  Theorem A: K_G^H
# ------------------------------------------------ exact fibre algebra (Section 4.3): functions z -> H as 4 polynomials in (a,y1,y2,y3), z = a + y
ZERO4 = (0, 0, 0, 0)
def qmul(p, q):
    a, b, c, d = p; e, f, g, h = q; m = pmul
    return [padd((1, m(a, e)), (-1, m(b, f)), (-1, m(c, g)), (-1, m(d, h))), padd((1, m(a, f)), (1, m(b, e)), (1, m(c, h)), (-1, m(d, g))),
            padd((1, m(a, g)), (-1, m(b, h)), (1, m(c, e)), (1, m(d, f))), padd((1, m(a, h)), (1, m(b, g)), (-1, m(c, f)), (1, m(d, e)))]
def vadd(*ts): return [padd(*[(c, f[i]) for c, f in ts]) for i in range(4)]
def pdot(f, g): return padd(*[(1, pmul(x, y)) for x, y in zip(f, g)])
def scal(p, f): return [pmul(p, x) for x in f]
def gmean(p):   # standard Gaussian mean on R^4
    return sum((v*prod(dfact(e-1) for e in k) for k, v in p.items() if all(e % 2 == 0 for e in k)), F(0))
def sphere_average(p):
    """average over y/|y| in S^2: {(i,s): c} stands for sum c a^i |y|^s"""
    o = {}
    for (i, b, c, d), v in p.items():
        if b % 2 == c % 2 == d % 2 == 0: s = b+c+d; o[i, s] = o.get((i, s), 0)+v*F(dfact(b-1)*dfact(c-1)*dfact(d-1), dfact(s+1))
    return {k: v for k, v in o.items() if v}
@lru_cache(None)
def fibre():
    X = [{tuple(int(i == j) for j in range(4)): F(1)} for i in range(4)]; one = {ZERO4: F(1)}; unit = [[one if i == j else {} for j in range(4)] for i in range(4)]
    z = X; zb = [X[0]]+[padd((-1, X[i])) for i in (1, 2, 3)]; r2 = padd(*[(1, pmul(x, x)) for x in X]); H2 = padd((1, r2), (-4, one)); H3 = padd((1, r2), (-6, one))
    con = lambda e, f: qmul(qmul(qmul(z, unit[e]), zb), unit[f])                                     # z e zbar f
    vec = lambda c: [unit[c], scal(H2, unit[c]), vadd((1, scal(X[c], z)), (F(-1, 4), scal(r2, unit[c])))]   # 1, |z|^2-4, <z,c>z-|z|^2 c/4
    def orth(f, L):
        for g in L: f = vadd((1, f), (-gmean(pdot(f, g))/gmean(pdot(g, g)), g))
        return f
    sec0 = [vec(0)+[z, scal(H3, z), [padd((3, X[0]))]+[padd((-1, X[i])) for i in (1, 2, 3)]]]
    sec1 = []
    for e, f, g in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        ze = qmul(z, unit[e]); V = vec(e)
        sec1.append(V+[ze, scal(H3, ze), orth(vadd((1, con(f, g)), (-1, con(g, f))), V), vadd((1, scal(X[e], unit[0])), (1, scal(X[0], unit[e]))), qmul(unit[e], z)])
    sec2 = []; S2 = [{(2, 3): 1, (3, 2): 1}, {(3, 1): 1, (1, 3): 1}, {(1, 2): 1, (2, 1): 1}, {(1, 1): 1, (2, 2): -1}, {(1, 1): 1, (2, 2): 1, (3, 3): -2}]
    for S in S2: sec2.append([vadd(*[(c, con(a, b)) for (a, b), c in S.items()]), vadd(*[(c, scal(X[a], unit[b])) for (a, b), c in S.items()])])
    SEC = [(sec0, [1]), (sec1, [1]*3), (sec2, [F(sum(c*c for c in S.values()), 2) for S in S2])]
    # (1) the 40 functions are nonzero, and their rotation-averaged Gram matrix is block diagonal with equal blocks (up to the factor |S|^2/2)
    allf = [(t, c, i, f) for t, (cp, _) in enumerate(SEC) for c, fs in enumerate(cp) for i, f in enumerate(fs)]; need(len(allf) == 40, 'fibre: 40 functions')
    G = [[[sphere_average(pdot(f, g)) for g in cp[0]] for f in cp[0]] for cp, _ in SEC]
    for x, (t, c, i, f) in enumerate(allf):
        for (s, d, j, g) in allf[:x+1]:
            m = sphere_average(pdot(f, g)); w = SEC[t][1][c]
            need(m == ({k: v*w for k, v in G[t][i][j].items()} if (t, c) == (s, d) else {}), 'fibre: rotation block structure')
    N = [[gmean(pdot(f, f)) for f in cp[0]] for cp, _ in SEC]; need(all(n > 0 for r in N for n in r), 'fibre: norms')
    for t, (cp, _) in enumerate(SEC): need(all(gmean(pdot(f, g)) == 0 for i, f in enumerate(cp[0]) for g in cp[0][:i]), 'fibre: orthogonality')
    # (2) their span is W = {v} + {(|z|^2-4) v} + {z e zbar v} + {all linear maps} + {(|z|^2-6) z v}, dimension 4+4+12+16+4
    gen = [unit[v] for v in range(4)]+[scal(H2, unit[v]) for v in range(4)]+[con(e, v) for e in (1, 2, 3) for v in range(4)]+[scal(X[i], unit[v]) for i in range(4) for v in range(4)]+[scal(H3, qmul(z, unit[v])) for v in range(4)]
    def rank(L):
        rows = [{(i, k): v for i, p in enumerate(f) for k, v in p.items()} for f in L]; r = 0
        while rows:
            p = rows.pop()
            if not p: continue
            r += 1; k = next(iter(p)); nr = []
            for q in rows:
                if k in q: c = q[k]/p[k]; q = {l: q.get(l, 0)-c*p.get(l, 0) for l in set(q) | set(p)}; q = {l: v for l, v in q.items() if v}
                nr.append(q)
            rows = nr
        return r
    need(len(gen) == 40 and rank(gen) == 40 and rank(gen+[f for *_, f in allf]) == 40, 'fibre: span')
    need([gmean(pdot(f, f)) for f in (z, scal(H3, z), scal(H2, unit[0]), vec(0)[2])] == [4, 48, 8, F(9, 2)], 'fibre: norms 4, 48, 8, 9/2')
    # (3) L = (z/2)(l + be(|z|^2-6)) and the constant 1 have inner products only with sector 0
    lin = []
    for h in (z, scal(H3, z), unit[0]):
        need(all(sphere_average(pdot(h, f)) == {} for t, c, i, f in allf if t), 'fibre: linear terms'); lin.append([sphere_average(pdot(h, f)) for f in sec0[0]])
    return dict(G=G, N=N, lin=lin, sec0=sec0[0])
# ------------------------------------------------ exact cell moments
def cell_moments(edges, kmax):
    """M[k,i] = int over cell i of x^k exp(-x^2/2) dx; an edge None means -oo (first) or +oo (last)"""
    n = len(edges)-1; s2 = arb(2).sqrt(); c = (arb.pi()/2).sqrt(); E = [None if x is None else Q(x) for x in edges]; g = [None if x is None else (-x*x/2).exp() for x in E]; M = arb_mat(kmax+1, n)
    for i in range(n):
        lo, hi = E[i], E[i+1]
        if lo is None: m0 = c*(-(hi/s2)).erfc()
        elif hi is None: m0 = c*(lo/s2).erfc()
        elif edges[i] >= 0: m0 = c*((lo/s2).erfc()-(hi/s2).erfc())
        else: m0 = c*((-(hi/s2)).erfc()-(-(lo/s2)).erfc())
        b = lambda k, j: arb(0) if E[j] is None else (E[j]**k*g[j] if k else g[j]); M[0, i] = m0; M[1, i] = b(0, i)-b(0, i+1)
        for k in range(2, kmax+1): M[k, i] = b(k-1, i)-b(k-1, i+1)+(k-1)*M[k-2, i]
    return M
@lru_cache(None)
def kgh_grid(A, na, nr):
    A = F(A); ea = [None]+[A*(2*i-na)/na for i in range(na+1)]+[None]; er = [A*i/nr for i in range(nr+1)]+[None]
    need(all(x < y for x, y in zip(ea[1:-2], ea[2:-1])) and er[0] == 0 and all(x < y for x, y in zip(er[:-2], er[1:-1])), 'weight grid is a partition of R x [0,oo)')
    mid = lambda E: np.array([float(E[1])-.3 if a is None else float(E[-2])+.3 if b is None else float(a+b)/2 for a, b in zip(E[:-1], E[1:])])
    a, r = np.meshgrid(mid(ea), mid(er), indexing='ij'); sh = a.shape; a, r = a.ravel(), r.ravel(); fib = fibre()
    ev = lambda p: sum((float(c)*a**k[0]*r**k[1] for k, c in p.items() if k[2] == k[3] == 0), np.zeros(len(a)))
    B = np.array([[ev(f[0]), ev(f[1])] for f in fib['sec0']])/np.sqrt([float(x) for x in fib['N'][0]])[:, None, None]
    return cell_moments(ea, 6), cell_moments(er, 8).transpose(), sh, a, r, B
def inv_exact(M):
    n = len(M); A = [[F(x) for x in r]+[F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for k in range(n):
        p = A[k][k]; need(p != 0, 'pivot'); A[k] = [x/p for x in A[k]]
        for i in range(n):
            if i != k: f = A[i][k]; A[i] = [x-f*y for x, y in zip(A[i], A[k])]
    return [r[n:] for r in A]
mom4 = lambda x: F(3, 2)+x*x/2                          # E|q|^4 = m,       x = sqrt(2m-3)
def mom6(x, kap): return 3+3*x*x+F(kap)/5*x**3           # E|q|^6 <= 6m-6 + (kappa/5) x^3 = 3 + 3x^2 + (kappa/5) x^3
def kgh_cover(D):
    """Section 4.6: the windows and [0,t_trivial] cover [0, 3 sqrt(2 pi)/8]; x_max >= sqrt 90; trivial bound on [0,t_trivial]"""
    ctx.prec = 80; W = D['windows']; t0 = F(D['t_trivial']); rho = F(D['rho']); eps = F(D['eps']); tmax = 3*(2*arb.pi()).sqrt()/8; xm = F(D['x_max'])
    need(0 < eps < 2 and 0 < rho <= 1, 'ranges'); need(F(W[0]['t'][0]) == t0, 'domain gap: first window does not start at t_trivial')
    for a, b in zip(W[:-1], W[1:]): need(F(a['t'][0]) < F(a['t'][1]) and F(b['t'][0]) <= F(a['t'][1]), 'domain gap: between windows %s and %s' % (a['t'], b['t']))
    need(F(W[-1]['t'][0]) < F(W[-1]['t'][1]) and Q(F(W[-1]['t'][1])) >= tmax, 'domain gap: last window ends below 3 sqrt(2 pi)/8')
    need(Q(xm) >= arb(90).sqrt() and xm*xm >= 90, 'x_max < sqrt 90')
    sl = 1/Q(F(D['K_target']))-(Q(t0)**2+Q(eps*rho*rho)); need(sl > 0, 'trivial bound on [0,t_trivial]')
    return '%d windows + [0,%s] cover [0, %s]; last edge %s; x_max %s >= sqrt 90 = %s; trivial slack %.2e' % (len(W), t0, tmax.str(12), W[-1]['t'][1], xm, arb(90).sqrt().str(12), low(sl))
def kgh_rho(D):
    """Section 4.4: E|q| <= rho for equivariant cubic chaos with E|q|^2 = 1; s <= a0+a2 s^2+a4 s^4+a6 s^6 on [0,oo), a6 >= 0, on cells of x covering [0,x_max]"""
    ctx.prec = 80; rho = Q(F(D['rho'])); C = D['rho_cells']; need(F(C[0][0]) == 0 and F(C[-1][1]) >= F(D['x_max']) and all(F(a[1]) == F(b[0]) for a, b in zip(C[:-1], C[1:])), 'domain gap: rho cells'); worst = 9.
    for lo, hi, *a in C:
        a0, a2, a4, a6 = map(F, a); need(a6 >= 0, 'rho: a6 < 0'); need(halfline_nonneg([Q(a0), arb(-1), Q(a2), arb(0), Q(a4), arb(0), Q(a6)], F(0)), 'rho: majorant fails')
        for x in (F(lo), F(hi)): v = rho-Q(a0+a2+a4*mom4(x)+a6*mom6(x, D['kappa_constant'])); need(v >= 0, 'rho: moment bound exceeds rho on [%s,%s]' % (lo, hi)); worst = min(worst, low(v))
    return 'E|q| <= %s on %d cells of x, min slack %.2e' % (D['rho'], len(C), worst)
def kgh_window(D, i):
    """Sections 4.3, 4.5, 4.6 for window i"""
    ctx.prec = 80; w = D['windows'][i]; eps, rho, kap = F(D['eps']), F(D['rho']), D['kappa_constant']; CT = 1/Q(F(D['K_target'])); dl, l, be = F(w['dl']), F(w['l']), F(w['be']); xm = F(D['x_max'])
    # --- fibre domination, exact rational LDL^T
    EV, E1, E2 = [[[F(x) for x in r] for r in w[k]] for k in ('EV', 'E1', 'E2')]; sub = lambda M, d: [[M[a][b]-(d[a] if a == b else 0) for b in range(len(M))] for a in range(len(M))]
    need(0 < dl < eps, 'dl range'); need(is_pd_exact(sub(EV, [-1, eps, eps])) and is_pd_exact(sub(EV, [eps-dl, 0, 0])), 'domination: E_V')
    for M in (E1, E2): need(is_pd_exact(sub(M, [-1, eps])) and is_pd_exact(sub(M, [eps, 0])), 'domination: E_1, E_2')
    fib = fibre(); g = D['grid']; XM, YM, sh, ga, gr, B = kgh_grid(g['A'], g['na'], g['nr']); sq = [[Q(x).sqrt() for x in N] for N in fib['N']]
    iV, i1, i2 = map(inv_exact, (EV, E1, E2)); one = [[1/eps]]
    def blocks(bs):
        n = sum(map(len, bs)); M = [[F(0)]*n for _ in range(n)]; o = 0
        for b in bs:
            for u in range(len(b)):
                for v in range(len(b)): M[o+u][o+v] = b[u][v]
            o += len(b)
        return M
    Ei = [blocks([iV, i1, one]), blocks([iV, i2, one, one, one]), blocks([one, one])]                 # E^(-1) on sectors of size 6, 8, 2
    def I(pol, mm): return sum((Q(c)*mm[a, s+2] for (a, s), c in pol.items()), arb(0))/arb.pi()       # Gaussian density on (a,|y|): |y|^2 e^(-r^2/2)/pi
    L = np.array([ga, gr])/2*(float(l)+float(be)*(ga*ga+gr*gr-6)); r2 = {(2, 0): F(1), (0, 2): F(1)}; u = {(0, 0): l-6*be, (2, 0): be, (0, 2): be}
    L2 = padd((F(1, 4), pmul(r2, pmul(u, u)))); L1 = padd((F(1, 2), pmul({(1, 0): F(1)}, u))); quads = []
    # --- one quadratic majorant c0+c1 s+c2 s^2 of Psi(s) for each node
    for s0, ks, *v in w['nodes']:
        b = np.einsum('i,ikq->kq', np.array(v), B); b[0] = b[0]+s0; up = 1/np.sqrt(((b+L)**2).sum(0)+ks*ks); um = 1/np.sqrt(((b-L)**2).sum(0)+ks*ks)
        need(np.isfinite(up).all() and np.isfinite(um).all() and (up > 0).all() and (um > 0).all(), 'weights not positive')
        ua = [arb(x) for x in up.tolist()]; va = [arb(x) for x in um.tolist()]; U = arb_mat(*sh, ua); V = arb_mat(*sh, va); R = arb_mat(*sh, [(1/x+1/y)/2 for x, y in zip(ua, va)])
        iw = XM*((U+V)*YM)*Q(F(1, 2)); id_ = XM*((U-V)*YM)*Q(F(1, 2)); rec = (XM*(R*YM))[0, 2]/arb.pi(); D0 = None
        for t in range(3):
            n = len(fib['N'][t]); d = [[None]*n for _ in range(n)]
            for a in range(n):
                for c in range(a+1): d[a][c] = d[c][a] = Q(Ei[t][a][c])-I(fib['G'][t][a][c], iw)/(sq[t][a]*sq[t][c])
            need(is_pd(d), 'D not positive definite'); D0 = arb_mat(d) if t == 0 else D0
        b0 = arb_mat(6, 1, [(Q(l)*I(fib['lin'][0][a], id_)+Q(be)*I(fib['lin'][1][a], id_))/2/sq[0][a] for a in range(6)]); b1 = arb_mat(6, 1, [I(fib['lin'][2][a], iw)/sq[0][a] for a in range(6)])
        x0, x1 = D0.solve(b0), D0.solve(b1); dot = lambda p, q: (p.transpose()*q)[0, 0]
        quads.append((12*Q(be*be/eps)+rec+I(L2, iw)+dot(b0, x0), 2*I(L1, id_)+2*dot(b0, x1), I({(0, 0): F(1)}, iw)+dot(b1, x1)))
    P = [(F(a), None if b is None else F(b), j) for a, b, j in w['pieces']]
    need(P[0][0] == 0 and P[-1][1] is None and all(a[1] is not None and a[1] == b[0] for a, b in zip(P[:-1], P[1:])), 'domain gap: pieces do not cover [0,oo)')
    # --- moment step on the cells of (sigma, x)
    smax = dl*rho; rc = [tuple(map(F, r[:4])) for r in w['rects']]; e = rect_cover(rc, lambda a, b, c, d: a < smax and c < xm, '(sigma,x)'); need(e[0] == 0 and e[1] >= smax and e[2] == 0 and e[3] >= xm, 'domain gap: (sigma,x) rectangle does not reach dl*rho or x_max')
    t1, t2 = map(F, w['t']); Cs = [CT-Q(t*t-2*l*t) for t in (t1, t2)]; worst = 9.
    for r in w['rects']:
        slo, shi, xlo, xhi = map(F, r[:4]); a0, a1, a2, a4, a6 = map(F, r[4:]); need(a1 >= 0 and a6 >= 0, 'a1, a6 >= 0')
        for lo, hi, j in P:
            c = [Q(a0)-quads[j][0], Q(a1)-quads[j][1], Q(a2)-quads[j][2], arb(0), Q(a4), arb(0), Q(a6)]
            need((bern_nonneg(c, lo, hi) is not None) if hi is not None else halfline_nonneg(c, lo), 'sextic majorant fails')
        for x in (xlo, xhi):
            for C in Cs:
                v = bern_nonneg([C-Q(a0), -Q(rho*a1), -Q(a2-1/dl), arb(0), -Q(a4*mom4(x)), arb(0), -Q(a6*mom6(x, kap))], slo, shi); need(v is not None, 'value inequality fails (sigma in [%.4f,%.4f], x = %s)' % (slo, shi, x)); worst = min(worst, v)
    return 'window t in [%s,%s]: %d nodes, %d pieces, %d (sigma,x) cells, min slack %.2e' % (t1, t2, len(quads), len(P), len(rc), worst)
def kgh_all(D, order):
    """the complete certificate needs EVERY window; the first rejected window rejects it (order only affects speed)"""
    need(sorted(order) == list(range(len(D['windows']))), 'all windows')
    for i in order:
        try: kgh_window(D, i)
        except Reject as e: raise Reject('window %02d: %s' % (i, e))
    return 'all windows'
def kgh_algebra(): fibre(); return '40-dimensional fibre space: span, orthogonality, blocks 1x6 + 3x8 + 5x2, linear terms, all exact'

# =====================================================================================================================  Theorems B, C: K_G(d->2), d = 3, 4
def lap(p):
    o = {}
    for k, v in p.items():
        for i, e in enumerate(k):
            if e >= 2: m = tuple(x-2*(i == j) for j, x in enumerate(k)); o[m] = o.get(m, 0)+v*e*(e-1)
    return {k: v for k, v in o.items() if v}
@lru_cache(None)
def sphere_setup(d, NU, NP):
    """bases of H_1, H_3 with values in R^2 split into parity (and circle frequency) blocks, and exact cell moments.  Functions depend on
    d = 3: (x1,x2,x3);   d = 4: (x1,x2), times rho^m cos(m psi) or rho^m sin(m psi) with x3 + i x4 = rho e^(i psi), rho^2 = 1-x1^2-x2^2."""
    ctx.prec = 64; P = lambda t: {k: F(v) for k, v in t.items()}; x1, x2, x3, ONE = P({(1, 0, 0): 1}), P({(0, 1, 0): 1}), P({(0, 0, 1): 1}), P({(0, 0, 0): 1})
    c1, c2 = P({(3, 0, 0): 1, (1, 2, 0): -3}), P({(0, 3, 0): 1, (2, 1, 0): -3})
    if d == 3:
        mean = lambda p: sum((v*F(dfact(a-1)*dfact(b-1)*dfact(c-1), dfact(a+b+c+1)) for (a, b, c), v in p.items() if a % 2 == b % 2 == c % 2 == 0), F(0)); w = [ONE]
        a1, a2 = P({(1, 0, 2): 4, (3, 0, 0): -1, (1, 2, 0): -1}), P({(0, 1, 2): 4, (0, 3, 0): -1, (2, 1, 0): -1}); a3, b3, z = P({(0, 0, 3): 2, (2, 0, 1): -3, (0, 2, 1): -3}), P({(2, 0, 1): 1, (0, 2, 1): -1}), P({(1, 1, 1): 1})
        BL = [([(a1, 0), (c1, 0), (a2, 1), (c2, 1)], [(x1, 0), (x2, 1)], 0), ([(a2, 0), (c2, 0), (a1, 1), (c1, 1)], [(x2, 0), (x1, 1)], 0), ([(a3, 0), (b3, 0), (z, 1)], [(x3, 0)], 0), ([(z, 0), (a3, 1), (b3, 1)], [(x3, 1)], 0)]
    else:
        # u = x1^2+x2^2 is uniform on [0,1], the angle is uniform: E x1^a x2^b = 2 (a-1)!!(b-1)!!/(a+b+2)!!
        mean = lambda p: sum((v*F(2*dfact(a-1)*dfact(b-1), dfact(a+b+2)) for (a, b, c), v in p.items() if a % 2 == b % 2 == 0), F(0)); r2 = P({(0, 0, 0): 1, (2, 0, 0): -1, (0, 2, 0): -1}); w = [ONE, r2, pmul(r2, r2), pmul(r2, pmul(r2, r2))]
        a1, a2 = P({(3, 0, 0): 3, (1, 2, 0): 3, (1, 0, 0): -2}), P({(0, 3, 0): 3, (2, 1, 0): 3, (0, 1, 0): -2}); hA, hB, hD = P({(2, 0, 0): 3, (0, 2, 0): 3, (0, 0, 0): -1}), P({(2, 0, 0): 1, (0, 2, 0): -1}), P({(1, 1, 0): 1})
        BL = [([(a1, 0), (c1, 0), (a2, 1), (c2, 1)], [(x1, 0), (x2, 1)], 0), ([(a2, 0), (c2, 0), (a1, 1), (c1, 1)], [(x2, 0), (x1, 1)], 0), ([(hA, 0), (hB, 0), (hD, 1)], [(ONE, 0)], 1), ([(hD, 0), (hA, 1), (hB, 1)], [(ONE, 1)], 1),
              ([(x1, 0), (x2, 1)], [], 2), ([(x2, 0), (x1, 1)], [], 2), ([(ONE, 0)], [], 3), ([(ONE, 1)], [], 3)]
    # --- completeness and orthogonality, exact.  Every function is lifted to a homogeneous polynomial on R^d and tested for harmonicity.
    trig = [[{(0, 0): F(1)}], [{(1, 0): F(1)}, {(0, 1): F(1)}], [{(2, 0): F(1), (0, 2): F(-1)}, {(1, 1): F(2)}], [{(3, 0): F(1), (1, 2): F(-3)}, {(2, 1): F(3), (0, 3): F(-1)}]]
    def lifts(p, m, deg):
        if d == 3: L = [p]
        else: L = [{(a, b)+k: v*t for (a, b, _), v in p.items() for k, t in tr.items()} for tr in trig[m]]
        out = []
        for q in L:
            h = {}
            for k, v in q.items():
                j = deg-sum(k); need(j >= 0 and j % 2 == 0, 'degree'); t = {k: v}
                for _ in range(j//2): t = pmul(t, {tuple(2*(i == s) for i in range(d)): F(1) for s in range(d)})
                h = padd((1, h), (1, t))
            out.append(h)
        return out
    sm = lambda p: sum((v*F(prod(dfact(e-1) for e in k), prod(d+2*i for i in range(sum(k)//2))) for k, v in p.items() if all(e % 2 == 0 for e in k)), F(0))    # mean over S^(d-1)
    for comp in (0, 1):
        full = [(q, deg) for deg, idx in ((3, 0), (1, 1)) for b in BL for f, i in b[idx] if i == comp for q in lifts(f, b[2], deg)]; dim = comb(d+2, 3)-d
        need(sum(g == 3 for _, g in full) == dim and sum(g == 1 for _, g in full) == d, 'completeness: dim H_3 = %d, dim H_1 = %d' % (dim, d)); need(all(lap(q) == {} and q and all(sum(k) == g for k in q) for q, g in full), 'harmonic and homogeneous')
        need(all(sm(pmul(full[i][0], full[j][0])) == 0 for i in range(len(full)) for j in range(i)), 'pairwise orthogonal')
        for b in BL:
            for idx, deg in ((0, 3), (1, 1)):
                for f, i in b[idx]: need(all(sm(pmul(q, q)) == mean(pmul(pmul(f, f), w[b[2]]))*(1 if d == 3 or b[2] == 0 else F(1, 2)) for q in lifts(f, b[2], deg)), 'reduced norm')
    # --- different blocks do not couple: N^(-1)_ii is even in every variable, N^(-1)_12 has the parity of x1 x2
    par = lambda p: {tuple(e % 2 for e in k) for k in p}
    allz = [(n, b[2], f, i) for n, b in enumerate(BL) for f, i in b[0]+b[1]]; need(all(len(par(f)) == 1 for _, _, f, _ in allz), 'definite parity'); need([par(f) for f in (a1, c1, a2, c2)] == [{(1, 0, 0)}]*2+[{(0, 1, 0)}]*2, 'parity of F')
    for n, m, f, i in allz:
        for n2, m2, f2, j in allz:
            if n2 < n and m == m2: s = [x ^ y for x, y in zip(*map(lambda t: next(iter(par(t))), (f, f2)))]; s = [x ^ y for x, y in zip(s, (1, 1, 0) if i != j else (0, 0, 0))]; need(any(s), 'blocks %d and %d couple' % (n2, n))
    # --- exact cell moments: E over the whole sphere of x1^a x2^b x3^c on cell (i,j), for even a, b, c
    ex = [(a, b, c) for a in range(0, 20, 2) for b in range(0, 20-a, 2) for c in (range(0, 20-a-b, 2) if d == 3 else (0,))]; UK = sorted({((a+b)//2, c) for a, b, c in ex}); PK = sorted({(a, b) for a, b, c in ex}); UM = arb_mat(len(UK), NU); PM = arb_mat(NP, len(PK))
    for r, (n, c) in enumerate(UK):
        A = (lambda i: sum((F((-1)**j*comb(n, j), 2*j+c+1)*F(i, NU)**(2*j+c+1) for j in range(n+1)), F(0))) if d == 3 else (lambda i: F(i*i, NU*NU)**(n+1)/(n+1)); V = [A(i) for i in range(NU+1)]
        for i in range(NU): UM[r, i] = Q(V[i+1]-V[i])
    an = [arb.pi()*i/(2*NP) for i in range(NP+1)]; C = [t.cos() for t in an]; S = [t.sin() for t in an]; C[NP] = S[0] = arb(0); C[0] = S[NP] = arb(1); J = {}
    for a, b in PK:                                       # reduction formulas for int cos^a sin^b; PK is sorted, so the smaller cases come first
        for i in range(NP):
            dd = lambda h: h(i+1)-h(i)
            J[a, b, i] = an[i+1]-an[i] if a == b == 0 else (dd(lambda k: -C[k]*S[k]**(b-1))+(b-1)*J[0, b-2, i])/b if a == 0 else (dd(lambda k: C[k]**(a-1)*S[k]**(b+1))+(a-1)*J[a-2, b, i])/(a+b); PM[i, PK.index((a, b))] = J[a, b, i]*2/arb.pi()
    t = (np.arange(NU)+.5)/NU; ph = (np.arange(NP)+.5)*np.pi/2/NP; T, H = np.meshgrid(t, ph, indexing='ij'); s = np.sqrt(1-T*T) if d == 3 else T
    return dict(BL=BL, w=w, mean=mean, F1=(a1, c1), F2=(a2, c2), x=(x1, x2), UM=UM, PM=PM, iU={k: i for i, k in enumerate(UK)}, iP={k: i for i, k in enumerate(PK)}, X=[(s*np.cos(H)).ravel(), (s*np.sin(H)).ravel(), T.ravel()], g=(3*arb.pi()/8 if d == 3 else Q(F(4, 3))))
def ipow(x, k):
    r = arb(1)
    for _ in range(k): r = r*x
    return r
def k2_cover(d, D):
    """Section 6.2: the cells cover {0 <= t2 <= t1, t1+t2 <= 2, t1 <= 4/pi}"""
    ctx.prec = 64; f4 = 4/arb.pi(); rc = [(F(c[0]), F(c[2]), F(c[1]), F(c[3])) for c in D['cells']]; need(all(r[0] < r[1] and r[2] < r[3] for r in rc), 'cells')
    def inside(a, b, c, e): return a+c < 2 and c < b and not Q(a) >= f4        # necessary for the open cell (a,b)x(c,e) to meet the interior
    x0, x1, y0, y1 = rect_cover(rc, inside, '(t1,t2)'); need(x0 == 0 and y0 == 0 and Q(x1) >= f4 and y1 >= 1, 'domain gap: cells do not reach t1 = 4/pi or t2 = 1')
    return '%d rational cells cover {0<=t2<=t1, t1+t2<=2, t1<=4/pi}; 4/pi = %s <= %s' % (len(rc), f4.str(12), x1)
def k2_cell(d, D, cell):
    """Sections 6.3, 6.4 on one closed cell [lo1,hi1]x[lo2,hi2] of (t1,t2)"""
    st = sphere_setup(d, D['NU'], D['NP']); ctx.prec = 64; lo, hi = [F(z) for z in cell[:2]], [F(z) for z in cell[2:4]]; fq = [F(z) for z in cell[4:8]]; k0, k1, k2 = cell[8:]
    c = Q(F(D['c'])); cf = float(F(D['c'])); G = st['g']; gf = float(G.mid()); CT = 1/Q(F(D['K_target'])); X = st['X']; NU, NP = D['NU'], D['NP']; need(F(D['c']) > 0, 'c > 0')
    ev = lambda p: sum(float(v)*X[0]**a*X[1]**b*X[2]**e for (a, b, e), v in p.items()); FF = [padd((fq[0], st['F1'][0]), (fq[1], st['F1'][1])), padd((fq[2], st['F2'][0]), (fq[3], st['F2'][1]))]
    p = [gf*float(lo[i]+hi[i])/2*X[i]-cf*ev(FF[i]) for i in (0, 1)]; r = p[0]**2+p[1]**2; nu = np.sqrt(r+k0*k0+(k1*X[0])**2+(k2*X[1])**2)+1e-9; sg = 1/(nu*nu+r); need(np.isfinite(nu).all() and (nu > 0).all() and np.isfinite(sg).all(), 'weights')
    nA = [arb(x) for x in nu.tolist()]; sA = [arb(x) for x in sg.tolist()]; iA = [1/x for x in nA]; mk = lambda L: st['UM']*(arb_mat(NU, NP, L)*st['PM'])
    m0 = mk(iA); m1 = mk([(2*s-s*s*n*n)*i for s, n, i in zip(sA, nA, iA)]); m2 = mk([s*s*i for s, i in zip(sA, iA)]); mn = mk(nA); iU, iP = st['iU'], st['iP']; mean = st['mean']
    def E(m, pol):                                        # E[weight * polynomial]; monomials odd in some variable vanish, the weight being even in every variable
        t = arb(0)
        for (a, b, e), v in pol.items():
            if a % 2 == b % 2 == e % 2 == 0: t = t+v*m[iU[(a+b)//2, e], iP[a, b]]
        return t
    aq = lambda q: {k: Q(v) for k, v in q.items()}; Fp = [aq(f) for f in FF]; xs = [aq(x) for x in st['x']]; nF = sum((mean(pmul(f, f)) for f in FF), F(0))
    # --- value: V(t) = E[nu + |p|^2/nu] - g^2 (t1^2+t2^2)/d + c|F|^2 is a sum of one quadratic in t1 and one in t2
    top = E(mn, {(0, 0, 0): arb(1)})+c*Q(nF)
    for i in (0, 1):
        top = top+c*c*E(m0, pmul(Fp[i], Fp[i])); b = -G*c*E(m0, pmul(xs[i], Fp[i])); h = G*G*(E(m0, pmul(xs[i], xs[i]))-Q(F(1, d))); A, B = Q(lo[i]), Q(hi[i]); e = lambda t: 2*b*t+h*t*t
        top = top+e(A).max(e(B))+(-h).max(arb(0))*((B-A)/2)**2
    need(top <= CT, 'value inequality fails at t near (%.4f,%.4f)' % (float(lo[0]+hi[0])/2, float(lo[1]+hi[1])/2))
    # --- matrix inequality, t = centre + delta: polynomial of degree 4 in delta
    Tc = [Q((a+b)/2) for a, b in zip(lo, hi)]; hw = [Q((b-a)/2) for a, b in zip(lo, hi)]; bl = [arb(0, (x*(1+arb('1e-12'))).upper()) for x in hw]; need(all(bl[i].contains(hw[i]) and bl[i].contains(-hw[i]) for i in (0, 1)), 'delta ball')
    ed = ((1, 0), (0, 1)); pd = [{(0, 0): padd((G*Tc[i], xs[i]), (-c, Fp[i])), ed[i]: padd((G, xs[i]))} for i in (0, 1)]
    def dmul(A, B):
        o = {}
        for e, u in A.items():
            for f, v in B.items(): k = (e[0]+f[0], e[1]+f[1]); o[k] = padd((1, o.get(k, {})), (1, pmul(u, v)))
        return o
    dadd = lambda A, B: {k: padd((1, A.get(k, {})), (1, B.get(k, {}))) for k in set(A) | set(B)}; pp = dadd(dmul(pd[0], pd[0]), dmul(pd[1], pd[1])); PP = {(i, j): (lambda z: (z, dmul(z, pp)))(dmul(pd[i], pd[j])) for i in (0, 1) for j in (0, 1)}
    es = [(i, j) for i in range(5) for j in range(5-i)]
    for hb, lb, fm in st['BL']:
        z = hb+lb; n = len(z); k = len(hb); Ge = {e: arb_mat(n, n) for e in es}
        for a in range(n):
            for b in range(a, n):
                w = aq(pmul(pmul(z[a][0], z[b][0]), st['w'][fm])); i, j = z[a][1], z[b][1]; W1, W2 = PP[i, j]
                for e in es:
                    v = E(m0, w) if e == (0, 0) and i == j else arb(0)
                    if e in W1: v = v-E(m1, pmul(w, W1[e]))
                    if e in W2: v = v+E(m2, pmul(w, W2[e]))
                    Ge[e][a, b] = v; Ge[e][b, a] = v
        N = [Q(mean(pmul(pmul(f, f), st['w'][fm]))) for f, _ in z]; G0 = Ge[0, 0]; R = arb_mat(n, k); Y = None
        for a in range(k): R[a, a] = arb(1)
        if n > k:                                         # any real matrix Y is allowed; the midpoint of the optimal one is taken
            Y = arb_mat(n-k, n-k, [G0[k+a, k+b]+(N[k+a] if a == b else 0) for a in range(n-k) for b in range(n-k)]).solve(arb_mat(n-k, k, [G0[k+a, b] for a in range(n-k) for b in range(k)])); Y = [[fl(Y[a, b].mid()) for b in range(k)] for a in range(n-k)]
            for a in range(n-k):
                for b in range(k): R[k+a, b] = -Y[a][b]
        K = {e: R.transpose()*(Ge[e]*R) for e in es}; B = arb_mat(k, k)
        for a in range(k):
            for b in range(k): B[a, b] = (N[a]/c if a == b else arb(0))-sum((Y[q][a]*N[k+q]*Y[q][b] for q in range(n-k)), arb(0))-K[0, 0][a, b]
        for e in es:
            if sum(e) >= 2: B = B-K[e]*(ipow(bl[0], e[0])*ipow(bl[1], e[1]))
        for s0 in (1, -1):
            for s1 in (1, -1):
                S = (B-K[1, 0]*(hw[0]*s0)-K[0, 1]*(hw[1]*s1)).tolist(); S = [[S[min(a, b)][max(a, b)] for b in range(k)] for a in range(k)]
                need(is_pd(S), 'matrix inequality fails at t near (%.4f,%.4f)' % (float(lo[0]+hi[0])/2, float(lo[1]+hi[1])/2))
    return low(CT-top)
def k2_cells(d, D, part, of):
    v = [k2_cell(d, D, c) for c in D['cells'][part::of]]; return '%d cells (part %d of %d), min value slack %.2e' % (len(v), part+1, of, min(v))
def k2_setup(d, D): sphere_setup(d, D['NU'], D['NP']); return 'H_1+H_3 on S^%d: dimensions, harmonicity, orthogonality, norms, block decoupling, all exact' % (d-1)

# =====================================================================================================================  Theorems 4, 5, 6 and Lemma P5
def upoly(*c): return [F(x) for x in c]                    # polynomials in u = r^2, lowest degree first
def um(*ps):
    o = [F(1)]
    for p in ps:
        n = [F(0)]*(len(o)+len(p)-1)
        for i, a in enumerate(o):
            for j, b in enumerate(p): n[i+j] += a*b
        o = n
    return o
def u_moment(p, n, d=None):
    """E p(u): u = chi-square(n) if d is None, u = Beta(n/2,(d-n)/2) otherwise"""
    return sum((a*prod(F(n+2*j, 1 if d is None else d+2*j) for j in range(i)) for i, a in enumerate(p)), F(0))
def profiles(n, d=None):
    """squared radial profiles of the O(n)xO(rest) blocks of degree 3 (Sections 7, 8), with their dimensions when d is finite"""
    u = upoly(0, 1)
    if d is None: j = upoly(-(n+2), 1); return j, [upoly(1), u, um(u, u), um(upoly(-n, 1), upoly(-n, 1)), um(u, u, u), um(u, j, j)], None
    j = upoly(-(n+2), d+2); v = upoly(1, -1); k = upoly(-n, d+2); e = d-n; hd = lambda p, l: comb(p+l-1, l)-(comb(p+l-3, l-2) if l >= 2 else 0) if p > 1 else int(l <= 1)
    B = [(um(u, u, u), (3, 0)), (um(u, j, j), (1, 0)), (um(u, u, v), (2, 1)), (um(v, k, k), (0, 1))]+([(um(u, v, v), (1, 2)), (um(v, v, v), (0, 3))] if e >= 2 else [])
    return j, [b for b, _ in B], sum(hd(n, l)*hd(e, m) for _, (l, m) in B)
def theorem4(eps='3/5', K_target='1.191335'):
    """eps E[phi^2/G] <= 1 for the six profiles, n = 4, by an exact rational majorant of 1/(c+ku).  No ball arithmetic except the final value of pi."""
    ctx.prec = 80; eps = F(eps); need(0 < eps < 2, 'eps'); n = 4; c, k = 1-eps/2, eps/12; j, B, _ = profiles(n); T = []; need(u_moment(um(upoly(0, 1), j), n) == 0, 'degree 3 profile orthogonal to degree 1')
    for b, m in zip(B, (5, 7, 9, 9, 9, 9)):
        # 1/(c+ku) = 1/a - k(u-m)/a^2 + k^2(u-m)^2/(a^2(c+ku)) <= the same with c in the last denominator, a = c+km
        a = c+k*m; maj = [x+y+z for x, y, z in zip([1/a, F(0), F(0)], [k*m/a**2, -k/a**2, F(0)], [k*k*m*m/(a*a*c), -2*k*k*m/(a*a*c), k*k/(a*a*c)])]
        v = eps*F(4, 3)*u_moment(um(b, maj), 3)/u_moment(b, n); need(v <= 1, 'block test fails, ratio %s' % v); T.append(v)   # E_chi4[f/(alpha r)] = (4/3) E_chi3[f] because alpha = 3 sqrt(2 pi)/16
    if eps == F(3, 5): need(T == [F(128, 133), F(32, 49), F(80, 161), F(2992, 3703), F(425, 1058), F(2182, 3703)], 'table of Section 7'); need(F(128)/(3*(12-eps)) == F(640, 171), '640/171')
    K = Q(F(128)/(3*(12-eps)))/arb.pi(); need(K > Q(F(K_target)), 'value'); return 'exact block ratios %s; K = %s/pi = %s' % (', '.join(map(str, T)), F(128)/(3*(12-eps)), K.str(14))
def pe(p, z):
    v = z*0
    for a in reversed(p): v = v*z+a
    return v
def quad(f, top, tol=60):
    v = acb.integral(f, 0, top, rel_tol=arb(2)**-tol, abs_tol=arb(2)**-tol); need(v.real.is_finite() and v.imag.contains(0), 'integral'); return v.real
def rpoly(p): return [Q(p[i//2]) if i % 2 == 0 else arb(0) for i in range(2*len(p)-1)]          # p(u) as a polynomial in r
def theorem5(key, K_target, data):
    ctx.prec = 90; ds, ns = key.split('->'); n = int(ns); d = None if ds == 'inf' else int(ds); DD = d or 1; lam, c, g, q0, q1, q2, q3 = map(F, data)
    need(0 <= lam < 1 and c > 0, 'lam, c'); need(q0 > 0 and q1 >= 0 and q3 >= 0 and (q2 >= 0 or q2*q2 < 4*q1*q3), 'radicand not certified positive')
    j, B, dim = profiles(n, d); need(u_moment(um(upoly(0, 1), j), n, d) == 0, 'degree 3 profile orthogonal to degree 1'); need(d is None or dim == comb(d+2, 3)-d, 'blocks do not fill H_3')
    A0, A1, A2, A3 = map(Q, (q0, q1, q2, q3)); s0 = A0.sqrt(); S = lambda z, an: (A0+A1*z**2+A2*z**4+A3*z**6).sqrt(analytic=an); tails = [arb(0)]; R = arb(14)
    if d is None:
        wt = lambda z: z**(n-1)*(-z*z/2).exp(); Z = arb(dfact(n-2))*((arb.pi()/2).sqrt() if n % 2 else 1)
        def I(p, h, maj):                                 # E[p h] with |p h| <= maj(r) for r >= 14; the omitted part is enclosed by the exact tail recursion
            t = sum((abs(a)*gauss_tail(i+n-1, R) for i, a in enumerate(maj)), arb(0)); tails.append(t); return (quad(lambda z, an: pe(p, z)*h(z, an)*wt(z), R)+ball(t))/Z
    else:
        wt = lambda z: z.sin()**(n-1)*z.cos()**(d-n-1); Z = quad(lambda z, an: wt(z), arb.pi()/2); I = lambda p, h, maj: quad(lambda z, an: pe(p, z.sin())*h(z.sin(), an)*wt(z), arb.pi()/2)/Z
    over = lambda p: [abs(a)/s0 for a in p]; worst = 9.                              # S >= sqrt(q0)
    for b in B: v = 1-Q(c)*I(rpoly(b), lambda z, an: 1/S(z, an), over(rpoly(b)))/Q(u_moment(b, n, d)); need(v >= 0, 'block test fails'); worst = min(worst, low(v))
    e = [1-g*j[0], -g*j[1]]; p = rpoly(um(upoly(0, 1), e, e)); l2 = 2*Q(lam)
    st = 1-DD*(I(p, lambda z, an: 1/(S(z, an)+l2), over(p))/n+Q(g*g/c*u_moment(um(upoly(0, 1), j, j), n, d)/n)); need(st >= 0, 'stationarity test fails')
    C = Q(lam)+I([arb(1)], S, [s0, A1.sqrt(), abs(A2).sqrt(), A3.sqrt()]); K = (1-Q(lam))/C; need(K >= Q(F(K_target)), 'value %s below target' % K.str(12))
    return 'K_G(%s) >= %s; min slack %.1e, %s; largest computed tail %s' % (key, K.str(13), min(worst, low(st)), 'dim H_3 = %d' % dim if d else 'all N', max(tails, key=float).str(3))
def theorem6(D):
    ctx.prec = 80; n = 4; eps = F(D['eps']); need(0 < eps < 2, 'eps'); e = Q(eps); al = 3*(2*arb.pi()).sqrt()/16; w1 = 9*arb.pi()/32; w3 = 3*arb.pi()/128; C0 = w1-e*w3; R = arb(12); tails = [arb(0)]
    need((4*al*al).overlaps(w1) and (w1/12).overlaps(w3), 'constants'); K = 1/C0; need(K >= Q(F(D['K_target'])), 'value below target')
    j, B, _ = profiles(4); B = [rpoly([x/u_moment(b, 4) for x in b]) for b in B]                                   # normalised; order (0,0),(1,0),(2,0),(0,1),(3,0),(1,1)
    def I(p, h, maj, low_=0):                              # E over the chi_4 density r^3 e^(-r^2/2)/2; low_ powers of r are already divided out
        t = sum((abs(a)*gauss_tail(i+3-low_, R) for i, a in enumerate(maj)), arb(0))/2; tails.append(t); return quad(lambda z, an: pe(p, z)*h(z, an)*z**(3-low_)*(-z*z/2).exp(), R, 40)/2+ball(t)
    # endgame on [tau0,1]: nu = G, sigma = tau, value = C0 identically
    tau0 = F(D['tau0']); need(0 < tau0 <= 1, 'tau0'); a0 = al*(1-e/2); inv = lambda z, an: 1/(a0+al*e*z*z/12); J = [I(p, inv, [abs(x)/a0 for x in p], 1) for p in B]; need(all(e*x <= 1 for x in J[1:]), 'endgame blocks')
    need(e*J[0]*(Q(F(3, 4))+Q(F(1, 4))/(1+Q(tau0)**2)) <= 1, 'endgame constant block'); C = [[F(z) for z in r] for r in D['cells']]; worst = 9.
    need(C[0][0] == 0 and C[-1][1] >= tau0 and all(a[1] >= b[0] for a, b in zip(C[:-1], C[1:])) and all(c[0] < c[1] for c in C), 'domain gap: tau cells')
    for tl, th, tm, s, kp in C:
        need(s >= 0 and kp > 0 and tm >= 0, 'cell data'); TL, TH, S, KP = Q(tl), Q(th), Q(s), Q(kp); P = lambda t: [arb(0), al*(t-e*S/2), arb(0), al*e*S/12]; pm, pl, a, ds = P(Q(tm)), P(TL), [arb(0), al], P(arb(0))
        nu = lambda z, an: (pe(pm, z)**2+KP*KP).sqrt(analytic=an); i1 = lambda p: I(p, lambda z, an: 1/nu(z, an), [abs(x)/KP for x in p])
        def rm(p, q):
            o = [arb(0)]*(len(p)+len(q)-1)
            for i, x in enumerate(p):
                for k, y in enumerate(q): o[i+k] = o[i+k]+x*y
            return o
        I0 = i1(B[0]); need(all(e*i1(p) <= 1 for p in B[1:]), 'cell blocks')
        Ir = I([arb(1)], lambda z, an: nu(z, an)/(nu(z, an)**2+pe(pl, z)**2), [1/KP]) if tl >= eps*s/2 else I0       # p(r;tau) >= p(r;tl) >= 0; else 1/(nu+p^2/nu) <= 1/nu
        need(e*(Q(F(3, 4))*I0+Q(F(1, 4))*Ir) <= 1, 'cell constant block'); maj = [abs(x) for x in pm]; maj[0] = maj[0]+KP
        c0 = I([arb(1)], nu, maj)+i1(rm(ds, ds))+e*w3*S*S; c1 = i1(rm(a, ds)); c2 = i1(rm(a, a))-w1; V = lambda t: c0+2*c1*t+c2*t*t; h = (TH-TL)/2
        v = C0-V(TL).max(V(TH))-(-c2).max(arb(0))*h*h; need(v >= 0, 'value inequality fails on [%s,%s]' % (tl, th)); worst = min(worst, low(v))
    return 'eps = %s: K >= 128/(3 pi (12-eps)) = %s; %d cells + endgame [%s,1]; min value slack %.1e; largest computed tail %s' % (eps, K.str(14), len(C), tau0, worst, max(tails, key=float).str(3))
def lemma_p5():
    """Section 10: |P_k xhat|^2 on S^3, n = 2, exactly; dim H_5 = 36"""
    ctx.prec = 80; U = lambda p: sum((a*F(1, i+1) for i, a in enumerate(p)), F(0)); half = lambda p: sum((a*F(2, 2*i+3) for i, a in enumerate(p)), F(0)); u = upoly(0, 1); L = [upoly(1)]
    for k in (1, 2):                                       # orthogonal polynomials for the weight u du on [0,1]
        p = [F(0)]*k+[F(1)]
        for q in L: f = U(um(u, p, q))/U(um(u, q, q)); p = [x-f*(q[i] if i < len(q) else 0) for i, x in enumerate(p)]
        L.append(p)
    m = [half(p)**2/U(um(u, p, p)) for p in L]; need(m == [F(8, 9), F(16, 225), F(24, 1225)], 'masses %s' % m); need(comb(8, 5)-comb(6, 3) == 36, 'dim H_5')
    return '|P1 xhat|^2, |P3 xhat|^2, |P5 xhat|^2 = %s; price c5/2 against true value %.4f c5' % (', '.join(map(str, m)), m[2])

# =====================================================================================================================  driver
def edit(D, f): D = copy.deepcopy(D); f(D); return D
def setk(**kw): return lambda D: D.update(kw)
def jobs_positive():
    H = load('KGH.json'); J = [('A', 'fibre algebra', kgh_algebra, ()), ('A', 'domain', kgh_cover, (H,)), ('A', 'rho', kgh_rho, (H,))]+[('A', 'window %02d' % i, kgh_window, (H, i)) for i in range(len(H['windows']))]
    for T, d, n in (('B', 3, 'K32.json'), ('C', 4, 'K42.json')): D = load(n); J += [(T, 'spherical harmonics', k2_setup, (d, D)), (T, 'domain', k2_cover, (d, D))]+[(T, 'cells %d' % k, k2_cells, (d, D, k, 4)) for k in range(4)]
    J += [('4', 'closed form', theorem4, ())]+[('5', k, theorem5, (k, v['K_target'], v['data'])) for k, v in load('theorem5.json').items()]
    S = load('theorem6.json'); return J+[('6', 'main', theorem6, (S['main'],)), ('6', 'one cell', theorem6, (S['one_cell'],)), ('P5', 'exact masses', lemma_p5, ())]
def crit(D, near):                                         # the cell whose centre is closest to a given point
    return min(D['cells'], key=lambda c: sum((float(F(c[i])+F(c[i+2]))/2-near[i])**2 for i in (0, 1)))
def jobs_control():
    """every job must be rejected.  The certificate data are kept, one ingredient is falsified."""
    H = load('KGH.json'); n = len(H['windows']); W = lambda i, f: edit(H, lambda D: f(D['windows'][i])); sc = lambda k, q: lambda w: w.update({k: str(F(w[k])*F(q))}); C = []
    # a single window may survive an inflated target (window 9 has slack 3e-3); the theorem needs all of them, so the complete certificate is tested
    od = [14]+[i for i in range(n) if i != 14]; C += [('K_G^H target 1.2125, complete certificate', kgh_all, (edit(H, setk(K_target='1.2125')), od))]
    for i in (12, 13, 15, 16): C.append(('K_G^H target 1.2125, window %d alone' % i, kgh_window, (edit(H, setk(K_target='1.2125')), i)))
    C += [('K_G^H target 1.2107, window 14 (one more digit)', kgh_window, (edit(H, setk(K_target='1.2107')), 14)), ('K_G^H dl * 0.95', kgh_window, (W(14, sc('dl', '19/20')), 14)), ('K_G^H dl * 1.05', kgh_window, (W(14, sc('dl', '21/20')), 14)), ('K_G^H dl * 1.001', kgh_window, (W(14, sc('dl', '1001/1000')), 14)), ('K_G^H eps 4/5 -> 81/100', kgh_window, (edit(H, setk(eps='81/100')), 14)),
          ('K_G^H l * 1.02', kgh_window, (W(14, sc('l', '51/50')), 14)), ('K_G^H beta * 1.1', kgh_window, (W(14, sc('be', '11/10')), 14)), ('K_G^H rho 0.982 -> 0.97', kgh_rho, (edit(H, setk(rho='97/100')),)), ('K_G^H rho 0.982 -> 0.99 in a window', kgh_window, (edit(H, setk(rho='99/100')), 14)),
          ('K_G^H kappa constant 337/5 -> 80', kgh_rho, (edit(H, setk(kappa_constant='80')),)), ('K_G^H x_max 9.49 -> 9.48', kgh_cover, (edit(H, setk(x_max='948/100')),)), ('K_G^H last window ends at 0.9399', kgh_cover, (W(n-1, lambda w: w.update(t=[w['t'][0], '0.9399'])),)),
          ('K_G^H gap of 1e-9 between two windows', kgh_cover, (W(7, lambda w: w.update(t=[str(F(w['t'][0])+F(1, 10**9)), w['t'][1]])),)), ('K_G^H a window removed', kgh_cover, (edit(H, lambda D: D['windows'].pop(5)),)), ('K_G^H trivial interval [0,0.24]', kgh_cover, (edit(H, lambda D: (D.update(t_trivial='0.24'), D['windows'][0].update(t=['0.24', '0.29']))),)),
          ('K_G^H one (sigma,x) cell removed', kgh_window, (W(3, lambda w: w['rects'].pop(17)), 3)), ('K_G^H one piece shortened by 1e-9', kgh_window, (W(3, lambda w: w['pieces'][4].__setitem__(1, str(F(w['pieces'][4][1])-F(1, 10**9)))), 3)), ('K_G^H sextic a0 - 1e-3', kgh_window, (W(3, lambda w: w['rects'][0].__setitem__(4, w['rects'][0][4]-1e-3)), 3))]
    for d, f, bad, cc in ((3, 'K32.json', '1.118', '61/100'), (4, 'K42.json', '1.1741', '48/100')):
        D = load(f); one = lambda E: (d, dict(E, cells=[crit(E, (.95, .95))]), 0, 1); nm = 'K_G(%d->2) ' % d; mv = lambda i, q: lambda E: E.update(cells=[c[:i]+[str(F(c[i])*F(q))]+c[i+1:] for c in E['cells']])
        C += [(nm+'target '+bad, k2_cells, one(edit(D, setk(K_target=bad)))), (nm+'c -> '+cc, k2_cells, one(edit(D, setk(c=cc)))), (nm+'c * 9/10', k2_cells, one(edit(D, setk(c=str(F(D['c'])*F(9, 10)))))), (nm+'F coefficients * 3/2', k2_cells, one(edit(edit(D, mv(4, '3/2')), mv(6, '3/2')))),
              (nm+'all weights kappa * 1/2', k2_cells, one(edit(D, lambda E: E.update(cells=[c[:8]+[x/2 for x in c[8:]] for c in E['cells']])))), (nm+'one cell removed', k2_cover, (d, edit(D, lambda E: E['cells'].remove(crit(E, (.95, .95)))))),
              (nm+'one cell shrunk by 1e-9', k2_cover, (d, edit(D, lambda E: crit(E, (.95, .95)).__setitem__(2, str(F(crit(E, (.95, .95))[2])-F(1, 10**9)))))), (nm+'cells stop at t1 = 5/4 < 4/pi', k2_cover, (d, edit(D, lambda E: E.update(cells=[c for c in E['cells'] if F(c[2]) <= F(5, 4)]))))]
    for k, v in load('theorem5.json').items():
        for nm, i, q in (('c * 1.01', 1, '101/100'), ('q0 * 0.95', 3, '19/20'), ('gam * 1.5', 2, '3/2'), ('gam * 0.5', 2, '1/2')): x = list(v['data']); x[i] = str(F(x[i])*F(q)); C.append(('Theorem 5 %s: %s' % (k, nm), theorem5, (k, '1', x)))
        C.append(('Theorem 5 %s: target + 0.001' % k, theorem5, (k, str(F(v['K_target'])+F(1, 1000)), v['data'])))
    S = load('theorem6.json')['main']; T = lambda f: (edit(S, f),); C += [('Theorem 4: eps = 31/50 (rational majorant)', theorem4, ('31/50',)), ('Theorem 4: target 1.1914', theorem4, ('3/5', '1.1914')), ('Theorem 6: eps = 7/10', theorem6, T(setk(eps='7/10'))), ('Theorem 6: target 1.2009', theorem6, T(setk(K_target='1.2009'))),
          ('Theorem 6: tau cell removed', theorem6, T(lambda D: D['cells'].pop(40))), ('Theorem 6: tau0 = 0.97', theorem6, T(setk(tau0='97/100'))), ('Theorem 6: kappa * 0.9 in a cell', theorem6, T(lambda D: (D.update(cells=D['cells'][:]), D['cells'][0].__setitem__(4, str(F(D['cells'][0][4])*F(9, 10))))))]
    return C
def run(job):
    t = time.time()
    try: r = (True, job[-2](*job[-1]))
    except Reject as e: r = (False, str(e))
    return r+(time.time()-t,)
if __name__ == '__main__':
    import multiprocessing as mp, platform, flint
    arg = sys.argv[1:]; nj = int(arg[arg.index('-j')+1]) if '-j' in arg else 4; pos, neg = 'controls' not in arg, 'positive' not in arg; T0 = time.time()
    print('verify_all_track_b.py   python %s, python-flint %s, numpy %s, %d processes' % (platform.python_version(), flint.__version__, np.__version__, nj)); good = True
    HEAD = {'A': 'Theorem A   K_G^H >= 1.2106', 'B': 'Theorem B   K_G(3->2) >= 1.1142', 'C': 'Theorem C   K_G(4->2) >= 1.164', '4': 'Theorem 4   K_G^H >= K_G(inf->4) >= 640/(171 pi) > 1.191335', '5': 'Theorem 5   nine real bounds', '6': 'Theorem 6   K_G^H >= 1.20081536 and 64/(17 pi)', 'P5': 'Lemma P5'}
    with mp.Pool(nj) as pool:
        JP = jobs_positive() if pos else []; JN = jobs_control() if neg else []; order = sorted(range(len(JP)+len(JN)), key=lambda i: (JP+JN)[i][-2].__name__); res = dict(zip(order, pool.imap(run, [(JP+JN)[i] for i in order], chunksize=1)))
    if pos:
        for h in HEAD:
            idx = [i for i, j in enumerate(JP) if j[0] == h]; ok = bool(idx) and all(res[i][0] for i in idx); good &= ok; print('\n%s  %s' % ('CERTIFIED     ' if ok else 'NOT CERTIFIED ', HEAD[h]))
            for i in idx: print('   %-4s %-20s %s' % ('ok' if res[i][0] else 'FAIL', JP[i][1], res[i][1]))
    if neg:
        print('\nNEGATIVE CONTROLS (one ingredient falsified; every one must be rejected)')
        for k, j in enumerate(JN): r = res[len(JP)+k]; good &= not r[0]; print('   %-8s %-50s %s' % ('ACCEPTED' if r[0] else 'rejected', j[0], r[1]))
        print('   %d of %d rejected' % (sum(not res[len(JP)+k][0] for k in range(len(JN))), len(JN)))
    print('\n%s   wall %.0f s, cpu %.0f s' % ('ALL OK' if good else 'SOMETHING IS WRONG', time.time()-T0, sum(r[2] for r in res.values()))); sys.exit(0 if good else 1)
