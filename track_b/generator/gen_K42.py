#!/usr/bin/env python3
"""Rigorous certificate K_G(4 -> 2) >= K_target with T = P1 - c P3 on S^3, ALL 2x4 matrices M (no isotropy assumption).
Proof: track_b_round2_push.md, Section 6 (same argument as cert_K32_arb.py, Section 5).  P1 a = g diag(t1,t2) x with g = 4/3, 0 <= t2 <= t1, t1+t2 <= 2, t1 <= 4/pi.
On S^3 the point is (x1,x2) in the unit disc (u = x1^2+x2^2 uniform on [0,1]) and a circle variable; the weights depend on (x1,x2) only.
H_3 = sum over circle frequency m of (polynomial in x1,x2) * rho^m cos/sin(m psi), rho^2 = 1-u: 4 + 2*3 + 2*2 + 2*1 = 16.
usage: cert_K42_arb.py part nparts   (env KT = target, C3 = coefficient)"""
import sys, os, json, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from flint import arb, arb_mat, ctx
from scipy.optimize import minimize
from arb_tools import Q, rat, is_pd
ctx.prec = 64
KT = F(os.environ.get('KT', '1.164')); C3 = F(os.environ.get('C3', '0.46')); CT = 1/Q(KT); G = Q(F(4, 3)); c_, g_ = float(C3), 4/3
NU, NP = 56, 56
# ---- polynomials {(a,b,c): coeff} in x1,x2,x3 ----
def mul(p, q):
    o = {}
    for (a, b, c), u in p.items():
        for (d, e, f), v in q.items():
            k = (a+d, b+e, c+f); w = u*v; o[k] = o[k]+w if k in o else w
    return o
def add(p, q):
    o = dict(p)
    for k, v in q.items(): o[k] = o[k]+v if k in o else v
    return o
P = lambda d: {k: F(v) for k, v in d.items()}
x1, x2, ONE = P({(1, 0, 0): 1}), P({(0, 1, 0): 1}), P({(0, 0, 0): 1})
RHO2 = P({(0, 0, 0): 1, (2, 0, 0): -1, (0, 2, 0): -1}); WM = [ONE, RHO2, mul(RHO2, RHO2), mul(RHO2, mul(RHO2, RHO2))]
f1a, f1b = P({(3, 0, 0): 3, (1, 2, 0): 3, (1, 0, 0): -2}), P({(3, 0, 0): 1, (1, 2, 0): -3})
f2a, f2b = P({(0, 3, 0): 3, (2, 1, 0): 3, (0, 1, 0): -2}), P({(0, 3, 0): 1, (2, 1, 0): -3})
hA, hB, hD = P({(2, 0, 0): 3, (0, 2, 0): 3, (0, 0, 0): -1}), P({(2, 0, 0): 1, (0, 2, 0): -1}), P({(1, 1, 0): 1})
df = lambda n: 1 if n <= 0 else n*df(n-2)
def mean(p):   # E x1^a x2^b on S^3 = (a-1)!!(b-1)!!/(4*6*...*(a+b+2))
    return sum((v*F(df(a-1)*df(b-1)*2, df(a+b+2)) for (a, b, c), v in p.items() if a % 2 == b % 2 == 0), F(0))
assert mean(ONE) == 1 and mean(mul(x1, x1)) == F(1, 4) and mean(RHO2) == F(1, 2)
# (cubic part, linear part, circle frequency m); second index = component of R^2
BLOCKS = [([(f1a, 0), (f1b, 0), (f2a, 1), (f2b, 1)], [(x1, 0), (x2, 1)], 0), ([(f2a, 0), (f2b, 0), (f1a, 1), (f1b, 1)], [(x2, 0), (x1, 1)], 0),
          ([(hA, 0), (hB, 0), (hD, 1)], [(ONE, 0)], 1), ([(hD, 0), (hA, 1), (hB, 1)], [(ONE, 1)], 1),
          ([(x1, 0), (x2, 1)], [], 2), ([(x2, 0), (x1, 1)], [], 2), ([(ONE, 0)], [], 3), ([(ONE, 1)], [], 3)]
# completeness, orthogonality to H_1 and pairwise orthogonality, frequency by frequency (weight rho^{2m})
assert sum(len(b[0])*(2 if b[2] else 1) for b in BLOCKS) == 2*16 and sum(len(b[1])*(2 if b[2] else 1) for b in BLOCKS) == 2*4
for fs, m in (([f1a, f1b, f2a, f2b, x1, x2], 0), ([hA, hB, hD, ONE], 1), ([x1, x2], 2)): assert all(mean(mul(mul(a, b), WM[m])) == 0 for i, a in enumerate(fs) for b in fs[:i])
FN = [mean(mul(f, f)) for f in (f1a, f1b, f2a, f2b)]
# ---- exact cell moments ----
EX = [(a, b, 0) for a in range(0, 20, 2) for b in range(0, 20-a, 2)]
UK = sorted({((a+b)//2, c) for a, b, c in EX}); PK = sorted({(a, b) for a, b, c in EX}); iU = {k: i for i, k in enumerate(UK)}; iP = {k: i for i, k in enumerate(PK)}
UE = [F(i*i, NU*NU) for i in range(NU+1)]
def u_mom():    # int u^n du over the cells of [0,1], edges (i/NU)^2
    M = arb_mat(len(UK), NU)
    for r, (n, c) in enumerate(UK):
        for i in range(NU): M[r, i] = Q((UE[i+1]**(n+1)-UE[i]**(n+1))/(n+1))
    return M
def p_mom():
    M = arb_mat(NP, len(PK)); an = [arb.pi()*i/(2*NP) for i in range(NP+1)]; C = [a.cos() for a in an]; S = [a.sin() for a in an]
    C[NP] = arb(0); S[0] = arb(0); C[0] = S[NP] = arb(1)
    I = {}
    def J(a, b, i):
        if (a, b, i) in I: return I[a, b, i]
        d = lambda h: h(i+1)-h(i)
        if a == 0 and b == 0: v = an[i+1]-an[i]
        elif a == 0: v = (d(lambda k: -C[k]*S[k]**(b-1))+(b-1)*J(0, b-2, i))/b
        else: v = (d(lambda k: C[k]**(a-1)*S[k]**(b+1))+(a-1)*J(a-2, b, i))/(a+b)
        I[a, b, i] = v; return v
    for (a, b), j in iP.items():
        for i in range(NP): M[i, j] = J(a, b, i)*2/arb.pi()
    return M
UM, PM = u_mom(), p_mom()
uc = ((np.arange(NU)+.5)/NU)**2; pc = (np.arange(NP)+.5)*np.pi/2/NP; U_, P_ = np.meshgrid(uc, pc, indexing='ij'); s_ = np.sqrt(U_); X_ = [(s_*np.cos(P_)).ravel(), (s_*np.sin(P_)).ravel(), U_.ravel()]
ev = lambda p, X: sum(float(v)*X[0]**a*X[1]**b*X[2]**c for (a, b, c), v in p.items())
# ---- float proposal on a small Gauss grid of the octant ----
gx, gw = np.polynomial.legendre.leggauss(11); gx = (gx+1)/2; gw = gw/2; gu, wu = gx**2, 2*gx*gw
uu, pp_ = [z.ravel() for z in np.meshgrid(gu, gx*np.pi/2, indexing='ij')]; W = np.outer(wu, gw).ravel(); ss = np.sqrt(uu); XF = [ss*np.cos(pp_), ss*np.sin(pp_), uu]
def fblk(X):
    o = []
    for h, l, m in BLOCKS:
        rm = np.maximum(1-X[2], 0)**(m/2); L = [(ev(f, X)*rm, i, float(mean(mul(mul(f, f), WM[m])))) for f, i in h+l]; o.append((np.array([a for a, _, _ in L]), np.array([i for _, i, _ in L]), np.array([n for *_, n in L]), len(h)))
    return o
FB = fblk(XF); FF = [ev(f, XF) for f in (f1a, f1b, f2a, f2b)]; FNf = np.array([float(n) for n in FN])
def pvec(q, t, X, f): return g_*t[0]*X[0]-c_*(q[0]*f[0]+q[1]*f[1]), g_*t[1]*X[1]-c_*(q[2]*f[2]+q[3]*f[3])
def Vf(q, t):
    p = np.array(pvec(q, t, XF, FF)); r = (p*p).sum(0); nu = np.sqrt(r+q[4]**2+q[5]**2*XF[0]**2+q[6]**2*XF[1]**2); V = W@(nu+r/nu)-g_**2/4*(t[0]**2+t[1]**2)+c_*(q[:4]**2*FNf).sum()
    m = 9
    for z, i, n, k in FB:
        a = z*p[i]; Gm = (z*(W/nu))@z.T*(i[:, None] == i)-(a*(W/(nu*(nu*nu+r))))@a.T; sc = np.sqrt(np.r_[n[:k]/c_, n[k:]]); Gm = Gm/sc[:, None]/sc
        S = np.eye(k)-Gm[:k, :k]+(Gm[:k, k:]@np.linalg.solve(np.eye(len(n)-k)+Gm[k:, k:], Gm[k:, :k]) if len(n) > k else 0); m = min(m, np.linalg.eigvalsh(S)[0])
    return V, m
xh = [XF[i]/ss for i in (0, 1)]; q_iso = np.array([W@(xh[0]*FF[0]), W@(xh[0]*FF[1]), W@(xh[1]*FF[2]), W@(xh[1]*FF[3])])/FNf
MEMO = []
def proposal(t, mu):
    st = [np.r_[q_iso*np.array([t[0], t[0], t[1], t[1]]), k, .1, .1] for k in (.1, .3)]
    if MEMO: st.append(min(MEMO, key=lambda m: (m[0][0]-t[0])**2+(m[0][1]-t[1])**2)[1])
    best = None
    for q in st:
        o = minimize(lambda q: Vf(q, t)[0], q, method='SLSQP', constraints=[dict(type='ineq', fun=lambda q: Vf(q, t)[1]-mu)], options=dict(maxiter=60, ftol=1e-7)); v, m = Vf(o.x, t)
        if m > mu-1e-3 and (best is None or v < best[0]): best = (v, o.x)
    if best: MEMO.append((t, best[1]))
    return best
def ipow(x, k):
    r = arb(1)              # x**k through repeated products: arb pow on a ball containing 0 returns nan
    for _ in range(k): r = r*x
    return r
# ---- arb verification of one t-cell ----
def verify(q, lo, hi):
    tc = [(float(a)+float(b))/2 for a, b in zip(lo, hi)]; fq = [rat(v) for v in q[:4]]
    f = [ev(h, X_) for h in (f1a, f1b, f2a, f2b)]; p = pvec([float(v) for v in fq], tc, X_, f); r = p[0]**2+p[1]**2; nu = np.sqrt(r+q[4]**2+q[5]**2*X_[0]**2+q[6]**2*X_[1]**2)+1e-9; sg = 1/(nu*nu+r)
    nA = [arb(float(v)) for v in nu]; iA = [1/v for v in nA]; sA = [arb(float(v)) for v in sg]
    mk = lambda L: UM*(arb_mat(NU, NP, L)*PM)
    m0 = mk(iA); m1 = mk([(2*s-s*s*n*n)*i for s, n, i in zip(sA, nA, iA)]); m2 = mk([s*s*i for s, i in zip(sA, iA)]); mn = mk(nA)
    def L(m, pol):
        t = arb(0)
        for (a, b, c), v in pol.items(): t = t+v*m[iU[(a+b)//2, c], iP[a, b]]
        return t
    aq = lambda d: {k: Q(v) for k, v in d.items()}
    # V(t) = c0 + 2 b_i t_i + h_i t_i^2 exactly quadratic, no cross term
    Fp = [aq(add({k: v*fq[0] for k, v in f1a.items()}, {k: v*fq[1] for k, v in f1b.items()})), aq(add({k: v*fq[2] for k, v in f2a.items()}, {k: v*fq[3] for k, v in f2b.items()}))]; c = Q(C3); xs = [aq(x1), aq(x2)]
    V = L(mn, {(0, 0, 0): arb(1)})+c*Q(sum(a*a*n for a, n in zip(fq, FN))); top = V
    for i in range(2):
        top = top+c*c*L(m0, mul(Fp[i], Fp[i])); b = -G*c*L(m0, mul(xs[i], Fp[i])); h = G*G*(L(m0, mul(xs[i], xs[i]))-Q(F(1, 4))); A, B = Q(lo[i]), Q(hi[i]); e = lambda t: 2*b*t+h*t*t
        top = top+e(A).max(e(B))+(-h).max(arb(0))*((B-A)/2)**2
    if not top <= CT: return 'V', float(top.mid()-CT.mid())
    # LMI on the whole cell.  t = tc + delta, G(delta) = sum_e delta^e G_e.  For any fixed Y (variational form of the Schur term),
    # S(delta) >= N_h/c - Y^T N_1 Y - R^T G(delta) R, R = [I; -Y].  Affine part: checked at the 4 vertices (PD is convex); degree >= 2 part: balls.
    Tc = [Q((a+b)/2) for a, b in zip(lo, hi)]; hw = [Q((b-a)/2) for a, b in zip(lo, hi)]; bl = [arb(0, (h*(1+arb('1e-12'))).upper()) if h > 0 else arb(0) for h in hw]
    E0 = (0, 0); ed = ((1, 0), (0, 1))
    pd = [{E0: add({k: G*Tc[i]*v for k, v in xs[i].items()}, {k: -c*v for k, v in Fp[i].items()}), ed[i]: {k: G*v for k, v in xs[i].items()}} for i in range(2)]
    def dmul(A, B):
        o = {}
        for e, u in A.items():
            for f, v in B.items():
                g = (e[0]+f[0], e[1]+f[1]); w = mul(u, v); o[g] = add(o[g], w) if g in o else w
        return o
    def dadd(A, B):
        o = dict(A)
        for e, v in B.items(): o[e] = add(o[e], v) if e in o else v
        return o
    pp = dadd(dmul(pd[0], pd[0]), dmul(pd[1], pd[1])); PP = {}
    for i in range(2):
        for j in range(i, 2): z = dmul(pd[i], pd[j]); PP[i, j] = PP[j, i] = (z, dmul(z, pp))
    es = [(i, j) for i in range(5) for j in range(5-i)]
    for hb, lb, fm in BLOCKS:
        z = hb+lb; n = len(z); k = len(hb); Ge = {e: arb_mat(n, n) for e in es}
        for a in range(n):
            for b in range(a, n):
                w = aq(mul(mul(z[a][0], z[b][0]), WM[fm])); i, j = z[a][1], z[b][1]; W1, W2 = PP[i, j]
                for e in es:
                    v = arb(0)
                    if e in W1: v = v-L(m1, mul(w, W1[e]))
                    if e in W2: v = v+L(m2, mul(w, W2[e]))
                    if e == E0 and i == j: v = v+L(m0, w)
                    Ge[e][a, b] = v; Ge[e][b, a] = v
        N = [Q(mean(mul(mul(f, f), WM[fm]))) for f, _ in z]; G0 = Ge[E0]
        if n > k:
            A11 = arb_mat(n-k, n-k, [G0[k+a, k+b]+(N[k+a] if a == b else 0) for a in range(n-k) for b in range(n-k)]); A12 = arb_mat(n-k, k, [G0[k+a, b] for a in range(n-k) for b in range(k)])
            Y = A11.solve(A12); Y = arb_mat(n-k, k, [arb(float(Y[a, b].mid())) for a in range(n-k) for b in range(k)])
        R = arb_mat(n, k)
        for a in range(k): R[a, a] = arb(1)
        for a in range(n-k):
            for b in range(k): R[k+a, b] = -Y[a, b]
        Rt = R.transpose(); K = {e: Rt*(Ge[e]*R) for e in es}; B = arb_mat(k, k)
        for a in range(k):
            for b in range(k): B[a, b] = (N[a]/c if a == b else arb(0))-sum((Y[r, a]*N[k+r]*Y[r, b] for r in range(n-k)), arb(0))-K[E0][a, b]
        for e in es:
            if sum(e) >= 2: B = B-K[e]*(ipow(bl[0], e[0])*ipow(bl[1], e[1]))
        for s0 in (1, -1):
            for s1 in (1, -1):
                S = B-K[1, 0]*(hw[0]*s0)-K[0, 1]*(hw[1]*s1); S = S.tolist()
                for a in range(k):
                    for b in range(a): S[a][b] = S[b][a]
                if not is_pd(S): return 'LMI', 0
    return None
CELLS = []
OUT = lambda lo, hi: bool(lo[1] >= hi[0]) or bool(lo[0]+lo[1] >= 2) or bool(Q(lo[0]) > 4/arb.pi())
def cell(lo, hi, depth, st):
    if OUT(lo, hi): return True
    st['tried'] += 1; t = [float(a+b)/2 for a, b in zip(lo, hi)]; h = float(hi[0]-lo[0]); why = None
    if t[1] > t[0]: t = [sum(t)/2]*2
    if sum(t) > 2: e = (sum(t)-2)/2; t = [t[0]-e, t[1]-e]
    for mu in ((.12, .04) if h > .07 else (.05, .012) if h > .02 else (.02, .005)):
        b = proposal(t, mu)
        if b is None or b[0] > float(CT.mid()): why = ('float', None if b is None else b[0]-float(CT.mid())); continue
        why = verify(b[1], lo, hi)
        if why is None: st['ok'] += 1; CELLS.append([str(z) for z in lo+hi]+[str(rat(v)) for v in b[1][:4]]+[float(abs(v)) for v in b[1][4:]]); return True
    if depth == 0: print('  FAIL cell', [float(z) for z in lo+hi], why, flush=True); return False
    m = [(a+b)/2 for a, b in zip(lo, hi)]
    return all([cell([a, b], [a+m[0]-lo[0], b+m[1]-lo[1]], depth-1, st) for a in (lo[0], m[0]) for b in (lo[1], m[1])])
if __name__ == '__main__':
    k, n = int(sys.argv[1]), int(sys.argv[2]); T0 = time.time(); st = dict(tried=0, ok=0); H = F(1, 8)
    L = [([H*i, H*j], [H*(i+1), H*(j+1)]) for i in range(11) for j in range(11)]; L = [c for c in L if not OUT(*c)]; L.sort(key=lambda c: abs(float(c[0][0]+c[0][1])-1.8)); L = L[k::n]
    ok = all([cell(a, b, int(os.environ.get('DEPTH', 6)), st) for a, b in L]); ok and json.dump(CELLS, open(os.path.join(os.environ['OUT'], '%s_%d.json' % (os.path.basename(__file__)[4:7], k)), 'w')); print(json.dumps(dict(target=str(KT), c=str(C3), part=k, of=n, top_cells=len(L), certified=bool(ok), **st, seconds=round(time.time()-T0, 1))), flush=True)
