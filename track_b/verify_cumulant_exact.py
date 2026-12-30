#!/usr/bin/env python3
"""Machine audit of cumulant_proof_complete.md.

THEOREM.  X = sum A_ijk :x_i x_j x_k:, A a real symmetric 3-tensor with |A|^2 = 1/6 (so E X^2 = 1).
          Then 0 <= kappa_4(X) <= 90 and |kappa_6(X)| <= (337/5) kappa_4(X)^(3/2).

Parts (all EXACT unless marked float):
  1. enumeration of the connected loopless 3-regular multigraphs on 4 and 6 labelled vertices, with multiplicities;
     cross-check of the total count against an independent brute-force/recursive pairing count
  2. contraction identities: kappa_4 and kappa_6 rewritten through G, F, S, U, D, w (formal identity of multigraphs)
  3. cross-check of the diagram formula against moments computed directly from polynomials (Fractions, random integer tensors)
  4. every Cauchy-Schwarz / spectral step on 10000 random and structured symmetric tensors (float, adversarial)
  5. the scalar inequality K^2 (1+3y^2/2)^3 > N(y)^2 on [0,1] by exact Bernstein coefficients
  6. negative controls
Uses only the standard library and numpy (numpy only in part 4).  Exit code 0 iff everything passes."""
import itertools, sys, time
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial
import numpy as np

T0 = time.time(); FAILS = []
def check(name, ok, info=''):
    print(('PASS  ' if ok else 'FAIL  ')+name+('   '+str(info) if info != '' else ''), flush=True)
    if not ok: FAILS.append(name)

# ------------------------------------------------------------------ 1. multigraphs
CANON = {}
def canon(r, edges):
    """canonical form of a multigraph on r labelled vertices: minimum over all relabellings (brute force)"""
    key = (r, tuple(sorted((min(e), max(e)) for e in edges)))
    if key not in CANON:
        CANON[key] = min(tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in key[1])) for p in itertools.permutations(range(r)))
    return CANON[key]
def connected(r, edges):
    seen = {0}; grew = True
    while grew:
        grew = False
        for a, b in edges:
            if (a in seen) != (b in seen): seen |= {a, b}; grew = True
    return len(seen) == r
def graphs(r):
    """all loopless 3-regular multigraphs on labelled vertices 0..r-1 as edge lists"""
    pairs = list(itertools.combinations(range(r), 2)); out = []
    def rec(i, deg, edges):
        if i == len(pairs):
            if deg == [3]*r: out.append(edges)
            return
        a, b = pairs[i]
        for m in range(min(3-deg[a], 3-deg[b])+1):
            d = list(deg); d[a] += m; d[b] += m
            if b == r-1 and d[a] != 3: continue          # last pair containing a
            rec(i+1, d, edges+[(a, b)]*m)
    rec(0, [0]*r, []); return out
def weight(r, edges):
    """number of perfect matchings of the 3r half-edges giving this labelled multigraph: (3!)^r / prod(edge multiplicity!)"""
    w = F(factorial(3)**r)
    for e in set(edges): w /= factorial(edges.count(e))
    if w.denominator != 1:
        raise ValueError(f"Expected integer multigraph weight, got {w}")
    return int(w)
def cumulant_table(r):
    t = defaultdict(int); lab = defaultdict(int)
    for g in graphs(r):
        if connected(r, g): t[canon(r, g)] += weight(r, g); lab[canon(r, g)] += 1
    return dict(t), dict(lab)
def count_pairings(blocks):
    """number of perfect matchings of half-edges in blocks of the given sizes with no pair inside a block (independent recursion)"""
    memo = {}
    def f(b):
        b = tuple(sorted(x for x in b if x))
        if not b: return 1
        if b in memo: return memo[b]
        first, rest = b[0], b[1:]; s = 0
        for i, x in enumerate(rest): s += x*f((first-1,)+rest[:i]+(x-1,)+rest[i+1:])
        memo[b] = s; return s
    return f(tuple(blocks))

NAMES = {
    'T1 (two double edges)':   (4, [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3)]),
    'T2 (K4)':                 (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    'J1 (hexagon, 3 double)':  (6, [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3, 4), (4, 5), (4, 5), (5, 0)]),
    'J2 (2 double, star)':     (6, [(0, 1), (0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (4, 5)]),
    'J3 (2 double, square)':   (6, [(0, 1), (0, 1), (2, 3), (2, 3), (0, 4), (1, 5), (2, 4), (3, 5), (4, 5)]),
    'J4 (1 double)':           (6, [(0, 1), (0, 1), (0, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]),
    'J5 (prism)':              (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
    'J6 (K33)':                (6, [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)])}
CLASS = {canon(r, e): n[:2] for n, (r, e) in NAMES.items()}
K4T, L4 = cumulant_table(4); K6T, L6 = cumulant_table(6)
check('1a two classes on 4 vertices, six classes on 6 vertices, all named', len(K4T) == 2 and len(K6T) == 6 and set(K4T) | set(K6T) == set(CLASS))
c4 = {CLASS[k]: v for k, v in K4T.items()}; c6 = {CLASS[k]: v for k, v in K6T.items()}
print('      labelled graphs :', {CLASS[k]: v for k, v in sorted(L4.items(), key=lambda z: CLASS[z[0]])}, {CLASS[k]: v for k, v in sorted(L6.items(), key=lambda z: CLASS[z[0]])})
print('      multiplicities  :', dict(sorted(c4.items())), dict(sorted(c6.items())))
check('1b kappa_4 = 1944 T1 + 1296 T2', c4 == {'T1': 1944, 'T2': 1296})
DOC6 = {                       # = 6^6 / prod(mult!) * (number of labelled graphs): 5832*120, 11664*90, 11664*180, 23328*180, 46656*60, 46656*10
        'J1': 699840, 'J2': 1049760, 'J3': 2099520, 'J4': 4199040, 'J5': 2799360, 'J6': 466560}
check('1c kappa_6 multiplicities equal the table of the document', c6 == DOC6, c6)
# independent total: connected = all - disconnected; the 2-vertex graph has 6 pairings; splits 4 = 2+2 (3 ways), 6 = 2+4 (15), 2+2+2 (15)
n2, n4, n6 = count_pairings([3]*2), count_pairings([3]*4), count_pairings([3]*6)
s4 = n4-3*n2**2; s6 = n6-15*n2*s4-15*n2**3
check('1d totals agree with an independent pairing count', sum(c4.values()) == s4 and sum(c6.values()) == s6 and n2 == 6, (n2, n4, n6, s4, s6))

# ------------------------------------------------------------------ 2. contraction identities as identities of multigraphs
class Expr:
    """linear combination of tensor networks; a network is a tuple of vertices, a vertex a triple of edge labels"""
    n = itertools.count()
    def __init__(s, t): s.t = t
    def __mul__(s, o): return Expr([(a*b, u+v) for a, u in s.t for b, v in o.t]) if isinstance(o, Expr) else Expr([(a*o, u) for a, u in s.t])
    __rmul__ = __mul__
    def graph(s):
        out = defaultdict(F)
        for c, vs in s.t:
            ends = defaultdict(list)
            for i, v in enumerate(vs):
                for l in v: ends[l].append(i)
            if not all(len(e) == 2 and e[0] != e[1] for e in ends.values()):
                raise ValueError("Invalid tensor network contraction edge")
            out[CLASS[canon(len(vs), [tuple(e) for e in ends.values()])]] += c
        return {k: v for k, v in out.items() if v}
def new(k): return ['e%d' % next(Expr.n) for _ in range(k)]
def A(a, b, c): return Expr([(F(1), ((a, b, c),))])
def G(a, b): x, y = new(2); return A(a, x, y)*A(b, x, y)
def FF(a, b, c, d): e, = new(1); return A(a, b, e)*A(c, d, e)                      # F_{ab,cd}
def S(a, b, c, d): return Expr([(q/3, v) for t in (FF(a, b, c, d), FF(a, c, b, d), FF(a, d, b, c)) for q, v in t.t])
def lincomb(*terms):
    o = defaultdict(F)
    for c, e in terms:
        for k, v in e.graph().items(): o[k] += F(c)*v
    return {k: v for k, v in o.items() if v}
a, b, c, d, e, f, g, h = new(8)
trG2 = G(a, b)*G(a, b); FFsw = FF(a, b, c, d)*FF(a, c, b, d); S2 = S(a, b, c, d)*S(a, b, c, d)
check('2a |G|^2 = |F|^2 = T1,  <F, F swapped> = T2,  |S|^2 = (T1 + 2 T2)/3', trG2.graph() == {'T1': 1} and (FF(a, b, c, d)*FF(a, b, c, d)).graph() == {'T1': 1} and FFsw.graph() == {'T2': 1} and S2.graph() == {'T1': F(1, 3), 'T2': F(2, 3)})
check('2b kappa_4 = 1296 (|G|^2 + (3/2)|S|^2)', lincomb((1296, trG2), (1944, S2)) == c4)
W = {'trS3': S(a, b, c, d)*S(c, d, e, f)*S(e, f, a, b), 'trG3': G(a, b)*G(b, c)*G(c, a), 'w2': A(a, b, e)*G(a, b)*A(c, d, e)*G(c, d),
     'DU': A(a, b, e)*G(e, c)*S(a, b, d, f)*A(d, f, c), 'U2': S(a, b, d, e)*A(d, e, c)*S(a, b, f, g)*A(f, g, c), 'Z': A(a, b, c)*A(d, e, c)*G(a, d)*G(b, e)}
for k, v in W.items(): print('      %-4s =' % k, ' + '.join('%s %s' % (q, n) for n, q in sorted(v.graph().items())))
COEF = {'trS3': F(135, 2), 'trG3': F(25), 'w2': F(45, 2), 'DU': F(165, 2), 'U2': F(45), 'Z': F(45)}
comb6 = lincomb(*[(46656*COEF[k], W[k]) for k in W], (-46656*45, W['trG3']))
check('2c kappa_6 = 6^6 [ (135/2) tr S^3 + 45 |U|^2 + (165/2) <D,U> + 25 tr G^3 + (45/2)|w|^2 + 45 (Z - tr G^3) ]', comb6 == c6)

# the finer identities used in Steps 4 and 5 of the document
FG = lambda a, b, c: (lambda x: A(a, b, x)*G(x, c))(new(1)[0]); M = lambda a, c, b, d: FF(a, b, c, d)               # M_(ac),(bd) = A_abe A_cde
def R(a, b, c): d, e = new(2); return FF(a, d, b, e)*A(d, e, c)
one_term = [("<FG,FG> = J1", FG(a, b, c)*FG(a, b, c), 'J1'), ("<FG,R> = J4", FG(a, b, c)*R(a, b, c), 'J4'), ("<R,R> = J5", R(a, b, c)*R(a, b, c), 'J5'),
            ("tr M^3 = J5", M(a, b, c, d)*M(c, d, e, f)*M(e, f, a, b), 'J5'), ("tr M^3 P = J6", M(a, b, c, d)*M(c, d, e, f)*M(e, f, b, a), 'J6')]
check('2d ' + ', '.join(n for n, _, _ in one_term), all(x.graph() == {j: 1} for _, x, j in one_term))
kinds = lambda p, q, r, s_: [('s', FF(p, q, r, s_)), ('c', FF(p, r, q, s_)), ('c', FF(p, s_, q, r))]; tally = defaultdict(int)
for (k1, x), (k2, y), (k3, z) in itertools.product(kinds(a, b, c, d), kinds(c, d, e, f), kinds(e, f, a, b)):
    (j, v), = (x*y*z).graph().items()
    if v != 1:
        raise ValueError(f"Expected unit coefficient, got {v}")
    tally[(k1+k2+k3).count('s'), j] += 1
check('2e 27 terms of tr S^3 by number of straight factors', dict(tally) == {(3, 'J1'): 1, (2, 'J4'): 6, (1, 'J5'): 12, (0, 'J5'): 4, (0, 'J6'): 4}, dict(tally))

# ------------------------------------------------------------------ 3. diagram formula against direct polynomial moments
def pmul(p, q):
    o = defaultdict(int)
    for m, x in p.items():
        for n, y in q.items(): o[tuple(i+j for i, j in zip(m, n))] += x*y
    return o
def gauss(p):
    s = 0
    for m, x in p.items():
        if all(i % 2 == 0 for i in m):
            for i in m: x *= factorial(i)//(2**(i//2)*factorial(i//2))
            s += x
    return s
def tensor_contract(A_, r, edges):
    """exact brute-force contraction of integer tensor A_ (dict of index triples) along a multigraph"""
    dim = 1+max(max(k) for k in A_); inc = [[i for i, ed in enumerate(edges) if v in ed] for v in range(r)]; tot = 0
    for idx in itertools.product(range(dim), repeat=len(edges)):
        t = 1
        for v in range(r):
            t *= A_[tuple(idx[i] for i in inc[v])]
            if t == 0: break
        tot += t
    return tot
rng = np.random.default_rng(20260101); ok3 = True
for trial in range(6):
    dim = 2; T = {}
    for m in itertools.combinations_with_replacement(range(dim), 3):
        v = int(rng.integers(-3, 4))
        for p in itertools.permutations(m): T[p] = v
    X = defaultdict(int)                       # sum A_ijk (x_i x_j x_k - d_ij x_k - d_ik x_j - d_jk x_i)
    for (i, j, k), v in T.items():
        m = [0]*dim
        for z in (i, j, k): m[z] += 1
        X[tuple(m)] += v
        for (p, q), s in (((i, j), k), ((i, k), j), ((j, k), i)):
            if p == q: m = [0]*dim; m[s] += 1; X[tuple(m)] -= v
    X2 = pmul(X, X); X4 = pmul(X2, X2); m2, m4, m6 = gauss(X2), gauss(X4), gauss(pmul(X4, X2))
    if gauss(X) != 0 or gauss(pmul(X2, X)) != 0:
        raise ValueError("Odd Gaussian moment did not vanish")
    val = {n[:2]: tensor_contract(T, r, ed) for n, (r, ed) in NAMES.items()}
    ok3 &= m2 == 6*sum(v*v for v in T.values()) and m4-3*m2**2 == sum(c4[k]*val[k] for k in c4) and m6-15*m4*m2+30*m2**3 == sum(c6[k]*val[k] for k in c6)
check('3  E X^2 = 6|A|^2 and both cumulant formulas agree with direct exact moments (6 random integer tensors)', ok3)

# ------------------------------------------------------------------ 4. stress test of every inequality
PER = list(itertools.permutations(range(3)))
def sym(T): return sum(T.transpose(p) for p in PER)/6
def random_tensor(k):
    n = int(rng.integers(1, 7)); t = k % 10
    if t < 4: T = rng.standard_normal((n,)*3)
    elif t < 6:                                      # few rank one terms, sizes over many scales
        T = np.zeros((n,)*3)
        for _ in range(int(rng.integers(1, 4))): u = rng.standard_normal(n); T += 10.**rng.uniform(-3, 0)*rng.choice([-1, 1])*np.einsum('i,j,k', u, u, u)
    elif t < 8:                                      # x_1 times a quadratic form, plus noise
        T = np.zeros((n,)*3); T[0] = np.diag(rng.standard_normal(n)); T = T+10.**rng.uniform(-6, 0)*rng.standard_normal((n,)*3)
    elif t == 8: T = rng.standard_normal((n,)*3)*(rng.random((n,)*3) < .3)
    else: T = np.zeros((n,)*3); T[tuple(rng.integers(0, n, 3))] = 1; T = T+rng.choice([0, 1e-3, .1])*rng.standard_normal((n,)*3)
    T = sym(T); q = np.sqrt((T*T).sum()); return T/q/np.sqrt(6) if q > 1e-9 else random_tensor(k+1)
STEPS = defaultdict(lambda: [-1., None]); NT = 10000; TOL = 1e-12; bad = defaultdict(int)
def le(name, x, y, scale):
    """record the largest value of x/y; x <= y is required up to TOL*scale"""
    if x > y+TOL*scale: bad[name] += 1
    if y > 1e-9*scale and x/y > STEPS[name][0]: STEPS[name][0] = x/y
def analyse(T):
    n = len(T); Fm = T.reshape(n*n, n); Gm = Fm.T@Fm; F4 = np.einsum('abe,cde->abcd', T, T); S4 = (F4+F4.transpose(0, 2, 1, 3)+F4.transpose(0, 3, 2, 1))/3
    # F4.transpose(0,2,1,3)_{abcd} = F_{ac,bd};  F4.transpose(0,3,2,1)_{abcd} = F_{ad,cb}
    Sm = S4.reshape(n*n, n*n); U = Sm@Fm; D = Fm@Gm; w = Fm.T@Gm.ravel(); g = np.sqrt((Gm*Gm).sum()); s = np.sqrt((S4*S4).sum())
    v = dict(g=g, s=s, T1=(Gm*Gm).sum(), T2=(F4*F4.transpose(0, 2, 1, 3)).sum(), trS3=np.trace(Sm@Sm@Sm), trG3=np.trace(Gm@Gm@Gm), w2=w@w, DU=(D*U).sum(), U2=(U*U).sum(), D2=(D*D).sum(), Z=np.einsum('abc,dec,ad,be', T, T, Gm, Gm, optimize=True), trG=np.trace(Gm), Gop=np.linalg.norm(Gm, 2))
    v['J1'] = v['trG3']; v['J2'] = v['w2']; v['J3'] = v['Z']
    M = F4.transpose(0, 2, 1, 3)                                          # M_{ac,bd} = sum_e A_abe A_cde
    v['J4'] = np.einsum('abx,xc,adf,bdg,fgc', T, Gm, T, T, T, optimize=True); v['J5'] = np.einsum('abcd,cdef,efab', M, M, M, optimize=True); v['J6'] = k33(T)
    v['k4'] = 1944*v['T1']+1296*v['T2']; v['k6'] = sum(DOC6[k]*v[k] for k in DOC6); return v
def k33(T):
    # vertices p1,p2,p3 and q1,q2,q3, one edge for each pair (p_i, q_j)
    Q = np.einsum('abc,def,adx,bey->cfxy', T, T, T, T, optimize=True)  # vertices p1,p2,q1,q2; open: p1-q3 (c), p2-q3 (f), p3-q1 (x), p3-q2 (y)
    R = np.einsum('xyz,cfz->cfxy', T, T, optimize=True)                # vertices p3,q3 joined by z
    return (Q*R).sum()
for k in range(NT):
    v = analyse(random_tensor(k)); g, s = v['g'], v['s']; g2, g3 = g*g, g**3; y = s/g
    le('tr G^2 <= (tr G)^2 = 1/36', v['T1'], 1/36, 1/36); bad['tr G = 1/6'] += abs(v['trG']-1/6) > 1e-12
    le('|T2| <= T1', abs(v['T2']), v['T1'], g2); le('s <= g', s, g, g); le('kappa_4 <= 90', v['k4'], 90, 90); le('0 <= kappa_4 (as -kappa_4 <= 0)', -v['k4'], 0, 90)
    le('|tr S^3| <= s^3', abs(v['trS3']), s**3, g3); le('|U|^2 <= s^2 g', v['U2'], s*s*g, g3); le('|D|^2 = tr G^3 <= g^3', v['D2'], g3, g3)
    le('|<D,U>| <= s g^2', abs(v['DU']), s*g2, g3); le('|w|^2 <= g^3', v['w2'], g3, g3); le('tr G^3 <= g^3', v['trG3'], g3, g3); le('Z <= tr G^3', v['Z'], v['trG3'], g3); le('0 <= Z (as -Z <= 0)', -v['Z'], 0, g3)
    for j in ('J1', 'J2', 'J3', 'J4', 'J5', 'J6'): le('|%s| <= T1^(3/2)' % j, abs(v[j]), g3, g3)
    N = 135/2*y**3+45*y*y+165/2*y+95/2; le('|kappa_6| <= 6^6 g^3 N(y)', abs(v['k6']), 46656*g3*N, 46656*g3*N); le('6^6 g^3 N(y) <= (337/5) kappa_4^(3/2)', 46656*g3*N, 67.4*v['k4']**1.5, 46656*g3)
    alt = 46656*(67.5*v['trS3']+45*v['U2']+82.5*v['DU']+25*v['trG3']+22.5*v['w2']+45*(v['Z']-v['trG3'])); bad['grouped form = graph form of kappa_6'] += abs(alt-v['k6']) > 1e-9*46656*g3
    bad['grouped form = graph form of kappa_4'] += abs(1296*g2+1944*s*s-v['k4']) > 1e-9*1296*g2; bad['|D|^2 = tr G^3'] += abs(v['D2']-v['trG3']) > 1e-12*g3
for name, (r, _) in STEPS.items(): print('      %-44s largest ratio %.9f' % (name, r))
check('4  %d tensors, every intermediate inequality and identity' % NT, not any(bad.values()), {k: int(v) for k, v in bad.items() if v} or '')
h3 = {(3,): 1, (1,): -3}; h32 = pmul(h3, h3); h34 = pmul(h32, h32); e2, e4, e6 = gauss(h32), F(gauss(h34), 36), F(gauss(pmul(h34, h32)), 216)
v = analyse(np.ones((1, 1, 1))/np.sqrt(6)); k6e = e6-15*e4+30
check('4b extremal case of kappa_4 <= 90: X = H_3/sqrt 6 has kappa_4 = 90 exactly', e2 == 6 and e4-3 == 90 and abs(v['k4']-90) < 1e-9 and abs(v['k6']-float(k6e)) < 1e-9*float(k6e), 'kappa_6 = %s, kappa_6/kappa_4^1.5 = %.4f' % (k6e, float(k6e)/90**1.5))

# ------------------------------------------------------------------ 5. scalar inequality, exact Bernstein certificate
def poly_mul(p, q):
    o = [F(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): o[i+j] += x*y
    return o
NPOLY = [F(95, 2), F(165, 2), F(45), F(135, 2)]; QPOLY = [F(1), F(0), F(3, 2)]
def bernstein_min(K, parts=64):
    """smallest Bernstein coefficient of K^2 Q^3 - N^2 (degree 6) over the subintervals [i/parts, (i+1)/parts]"""
    P = [K*K*u-v for u, v in zip(poly_mul(QPOLY, poly_mul(QPOLY, QPOLY)), poly_mul(NPOLY, NPOLY))]; n = 6; best = None
    for t in range(parts):
        lo, w = F(t, parts), F(1, parts); q = [sum((P[i]*comb(i, j)*lo**(i-j) for i in range(j, n+1)), F(0))*w**j for j in range(n+1)]
        for i in range(n+1):
            val = sum((F(comb(i, j), comb(n, j))*q[j] for j in range(i+1)), F(0)); best = val if best is None else min(best, val)
    return best
check('5a K = 337/5: all 64*7 Bernstein coefficients > 0', bernstein_min(F(337, 5)) > 0, 'min = %.6f' % float(bernstein_min(F(337, 5))))
check('5b K = 68  : all 64*7 Bernstein coefficients > 0', bernstein_min(F(68)) > 0, 'min = %.6f' % float(bernstein_min(F(68))))
xm = F(949, 100); check('5c (949/100)^2 >= 90 exactly', xm**2 >= 90, str(xm**2))
# quaternionic transfer: sphere moments of S^3 and the resulting identities
odd = lambda n: 1 if n <= 0 else n*odd(n-2)
sph = lambda k: F(odd(k-1), 1)/__import__('functools').reduce(lambda p, i: p*(4+2*i), range(k//2), 1)
check('5d moments of a coordinate of S^3: 1/4, 1/8, 5/64; hence E X^2 = 1, E X^4 = 2m, E X^6 = 5 E|q|^6 for X = 2<e,q>', (sph(2), sph(4), sph(6)) == (F(1, 4), F(1, 8), F(5, 64)) and (4*sph(2), 16*sph(4), 64*sph(6)) == (1, 2, 5))

# ------------------------------------------------------------------ 6. negative controls
yy = F(9, 25); val = lambda K: K*K*(1+F(3, 2)*yy*yy)**3-(NPOLY[0]+NPOLY[1]*yy+NPOLY[2]*yy**2+NPOLY[3]*yy**3)**2
sup = max((sum(float(c_)*t**i for i, c_ in enumerate(NPOLY))/(1+1.5*t*t)**1.5, t) for t in [i/2000 for i in range(2001)]); ts = F(sup[1]).limit_denominator(2000)
valt = lambda K: K*K*(1+F(3, 2)*ts*ts)**3-sum(c_*ts**i for i, c_ in enumerate(NPOLY))**2
check('6a K = 67 rejected with an exact witness y (sup of the ratio is %.4f at y = %s)' % (sup[0], ts), bernstein_min(F(67)) < 0 and valt(F(67)) < 0)
check('6b x_max = 948/100 rejected (948/100)^2 < 90', F(948, 100)**2 < 90)
check('6c wrong multiplicities rejected (1944 -> 972, factor 2 in one kappa_6 term)', c4 != {'T1': 972, 'T2': 1296} and lincomb(*[(46656*COEF[k]*(2 if k == 'DU' else 1), W[k]) for k in W], (-46656*45, W['trG3'])) != c6)
fal = [0, 0, 0]
for k in range(400):
    v = analyse(random_tensor(k)); g, s = v['g'], v['s']; fal[0] += v['U2'] > .5*s*s*g; fal[1] += v['w2'] > .5*g**3; fal[2] += v['k4'] > 45
check('6d halving a constant is detected by the stress test (|U|^2, |w|^2, kappa_4 <= 45)', min(fal) > 0, fal)
check('4c equality in |kappa_6| <= 6^6 g^3 N(y) at X = H_3/sqrt 6 (g = 1/6, y = 1), exactly', F(46656, 216)*sum(NPOLY) == k6e == 52380)
print('CUMULANT AUDIT', 'ALL PASS' if not FAILS else 'FAILED: %s' % FAILS, ' seconds %.1f' % (time.time()-T0)); sys.exit(1 if FAILS else 0)
