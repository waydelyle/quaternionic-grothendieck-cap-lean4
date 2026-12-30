#!/usr/bin/env python3
"""Rigorous certificate  K_G^H > 1/CT  for the cubic kernel T = P1 - eps P3 (quaternionic, equivariant).
Port of the chaos-moment method of arXiv:2609.25462 to H.  Proof: track_b_round2_push.md, Sections 2 to 4.
Every accepted inequality is checked in flint.arb; floats only propose data.  There is NO truncation and NO tail constant:
the weights are constant on product cells that cover the whole half plane, outer strips included, and cell moments are exact (erfc).
usage: cert_KGH_moment_arb.py profile_index|rho|cover   (profiles in kgh_profiles.json)"""
import sys, os, json, time, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]
from fractions import Fraction as F
from flint import arb, arb_mat, ctx
from scipy.optimize import linprog
from arb_tools import Q, rat, cell_moments, is_pd, bern_nonneg, halfline_nonneg
import kgh_fiber as K
ctx.prec = 80
DB = json.load(open(os.path.join(H, 'kgh_profiles.json')))
EPS = F(DB['eps']); CT = 1/Q(F(os.environ.get('KT', DB['K_target']))); RHO = F(DB['rho']); K6 = F(337, 25)      # 67.4/5, cumulant constant 337/5
XMAX = F(949, 100); assert XMAX**2 >= 90                                                     # kappa_4 = 2m-3 = x^2 <= 90
mom4 = lambda x: F(3, 2)+x*x/2                      # E|q|^4 / sigma^4
mom6 = lambda x: 3+3*x*x+K6*x**3                    # E|q|^6 / sigma^6  (upper bound)
# ---------------- majorant LP (float proposal) ----------------
SG = np.concatenate([np.linspace(0, .5, 51), np.linspace(.52, 1.4, 45), np.geomspace(1.42, 70, 260)])
FG = np.concatenate([np.linspace(0, 2, 8001), np.geomspace(2, 70, 9001)]); FP = np.array([FG**0, FG, FG**2, FG**4, FG**6]).T
def powers(s): return np.array([s**0, s, s**2, s**4, s**6]).T
def lp(f, rows, RH, ff=None, S=SG, FG=FG, FP=FP):
    for it in range(6):                    # cutting planes on the fine grid
        r = lp1(f, rows, RH, ff, S, FG, FP)
        if r is None or ff is None or r[2] < 2e-6: return r and r[:2]
        g = r[3]; k = [b[0]+int(g[b].argmax()) for b in np.array_split(np.arange(len(FG)), 170)]; k = [x for x in k if g[x] > 0]
        S = np.concatenate([S, FG[k]]); f = np.concatenate([f, ff[k]])
    return r[:2]
def lp1(f, rows, RH, ff, S, FG, FP):
    """min over p >= f of max over (sigma, m, n6, const) rows of the moment functional"""
    s = S/.3; w = 1+s**3; A = -np.array([s**0, s, s**2, s**4, s**6]).T/w[:, None]; c = np.array([[1, RH*g/.3, (g/.3)**2, m*(g/.3)**4, n6*(g/.3)**6] for g, m, n6, _ in rows])
    sc = np.maximum(np.abs(c).max(0), 1e-6); A = A/sc; c = c/sc
    A1 = np.hstack([A, np.zeros((len(A), 1))]); A2 = np.hstack([c, -np.ones((len(c), 1))]); b2 = np.array([k for *_, k in rows])
    r = linprog([0]*5+[1], A_ub=np.vstack([A1, A2]), b_ub=np.concatenate([-f/w, b2]), bounds=[(None, None), (0, 4*.3*sc[1]), (-20*.09*sc[2], 20*.09*sc[2]), (-20*.3**4*sc[3], 20*.3**4*sc[3]), (1e-9, 40*.3**6*sc[4]), (None, None)], method='highs-ds', options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    if r.status: return None
    up = 0; g = None
    a = r.x[:5]/sc/np.array([1, .3, .3**2, .3**4, .3**6])
    if ff is not None:                     # lift a_0 over the fine grid, a proposal only: majorisation is re-proved in arb
        g = (ff-FP@a)/(1+FG**2); up = max(0, g.max())+1e-6; a[0] += up; a[2] += up; r.x[5] += 2*up
    return [F(float(x)) for x in a], r.x[5], up, g
# ---------------- profile data ----------------
class Prof:
    def __init__(s, p, na=208, nr=104, A=5.2, verbose=True):
        s.p = p; eps = float(EPS); dl, kap, th, k1, k2, l, be, ks = p
        s.dl, s.l, s.be = rat(dl), rat(l), rat(be); s.EV, s.E1, s.E2 = [[[rat(x+(1e-7 if i == j else 0)) for j, x in enumerate(r)] for i, r in enumerate(m)] for m in K.mats(eps, dl, kap, th, k1, k2)]
        for m in (s.EV, s.E1, s.E2):
            for i in range(len(m)):
                for j in range(i): m[i][j] = m[j][i]
        e = EPS; d = s.dl; assert 0 < d < e
        sub = lambda M, dg: [[Q(M[i][j]-(dg[i] if i == j else 0)) for j in range(len(M))] for i in range(len(M))]
        # domination conditions, strict in arb
        assert is_pd(sub(s.EV, [-1, e, e])) and is_pd(sub(s.EV, [e-d, 0, 0])), 'EV'
        for M in (s.E1, s.E2): assert is_pd(sub(M, [-1, e])) and is_pd(sub(M, [e, 0])), 'ER'
        s.edgA = [None]+[F(A).limit_denominator(100)*(2*i-na)/na for i in range(na+1)]+[None]; s.edgR = [F(A).limit_denominator(100)*i/nr for i in range(nr+1)]+[None]
        s.X = cell_moments(s.edgA, 6); s.YT = cell_moments(s.edgR, 8).transpose()
        mid = lambda E: np.array([(float(E[1])-.3) if a is None else (float(E[-2])+.3) if b is None else (float(a)+float(b))/2 for a, b in zip(E[:-1], E[1:])])
        a, r = np.meshgrid(mid(s.edgA), mid(s.edgR), indexing='ij'); s.sh = a.shape; a = a.ravel(); r = r.ravel()
        def ev(q): return sum((float(c)*a**k[0]*r**k[1] for k, c in q.items() if k[2] == k[3] == 0), np.zeros(len(a)))
        s.B = np.array([[ev(f[0]), ev(f[1])] for f in K.sec0])/K.nr[0][:, None, None]; r2 = a*a+r*r; s.L = np.array([a, r])/2*(l+be*(r2-6))
        mb = lambda *b: s.blk(b); one = [[EPS]]
        s.M = [mb(s.EV, s.E1, one), mb(s.EV, s.E2, one, one, one), mb(one, one)]; s.Mi = [m.inv() for m in s.M]
        s.sq = [[Q(x).sqrt() for x in N] for N in K.NRM]
    @staticmethod
    def blk(b):
        n = sum(map(len, b)); M = arb_mat(n, n); i = 0
        for x in b:
            for u in range(len(x)):
                for v in range(len(x)): M[i+u, i+v] = Q(x[u][v])
            i += len(x)
        return M
    def I(s, pol, mm): return sum((Q(c)*mm[i, j+2] for (i, j), c in pol.items()), arb(0))/arb.pi()   # density a^i rho^{j+2} e^{-r^2/2}/pi
    def node(s, s0, ks, v):
        b = np.einsum('i,ikq->kq', v, s.B); b[0] = b[0]+s0; up = 1/np.sqrt(((b+s.L)**2).sum(0)+ks*ks); um = 1/np.sqrt(((b-s.L)**2).sum(0)+ks*ks)
        U = arb_mat(*s.sh, [arb(float(x)) for x in up]); V = arb_mat(*s.sh, [arb(float(x)) for x in um]); one = arb(1)
        Wm = arb_mat(*s.sh, [(one/arb(float(x))+one/arb(float(y)))/2 for x, y in zip(up, um)])
        iw = s.X*((U+V)*s.YT)*Q(F(1, 2)); id_ = s.X*((U-V)*s.YT)*Q(F(1, 2)); w = (s.X*(Wm*s.YT))[0, 2]/arb.pi()
        D = []
        for t in range(3):
            n = len(K.SEC[t]); d = [[s.Mi[t][i, j]-s.I(K.G[t][i][j], iw)/(s.sq[t][i]*s.sq[t][j]) for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i): d[i][j] = d[j][i]      # both entries enclose the same real number
            if not is_pd(d): return None
            D.append(d)
        n = 6; l, be = Q(s.l), Q(s.be)
        b0 = arb_mat(n, 1, [(l*s.I(K.LIN[0][i], id_)+be*s.I(K.LIN[1][i], id_))/2/s.sq[0][i] for i in range(n)])
        b1 = arb_mat(n, 1, [s.I(K.LIN[2][i], iw)/s.sq[0][i] for i in range(n)]); Dm = arb_mat(D[0]); x0 = Dm.solve(b0); x1 = Dm.solve(b1)
        dot = lambda u, v: (u.transpose()*v)[0, 0]
        r2 = {(2, 0): F(1), (0, 2): F(1)}
        def pm(p, q):
            o = {}
            for (i, j), c in p.items():
                for (k, m), d in q.items(): o[(i+k, j+m)] = o.get((i+k, j+m), 0)+c*d
            return o
        u = {(0, 0): s.l-6*s.be, (2, 0): s.be, (0, 2): s.be}; L2 = {k: c/4 for k, c in pm(r2, pm(u, u)).items()}; L1 = {k: c/2 for k, c in pm({(1, 0): F(1)}, u).items()}
        c0 = 12*Q(s.be)**2/Q(EPS)+w+s.I(L2, iw)+dot(b0, x0); c1 = 2*s.I(L1, id_)+2*dot(b0, x1); c2 = s.I({(0, 0): F(1)}, iw)+dot(b1, x1)
        return c0, c1, c2
def certify(i, budget=2500):
    T0 = time.time(); q = DB['profiles'][i]; p = np.array(q['p']); t1, t2 = map(F, q['t']); s = Prof(p)
    import kgh_fast as f
    f.setup(30, 24, 7.5); f.MARG = .0015; f.SN = np.array([0, .025, .05, .075, .1, .125, .15, .18, .21, .25, .3, .36, .43, .52, .63, .78, 1., 1.4, 2.2, 5., 12.]); f.KM = tuple(k/max(p[7], .004) for k in [.004, .012]+list(.025*1.16**np.arange(30)))
    P, info = f.psi_all(p, float(EPS)); keep = sorted(set((P[:, 0]+SG[:, None]*(P[:, 1]+SG[:, None]*P[:, 2])).argmin(1)))
    N = [(info[k][:3], s.node(*info[k][:3])) for k in keep]; N = [x for x in N if x[1] is not None]; RAW = [x[0] for x in N]; N = [x[1] for x in N]; OUTR = []
    Nf = np.array([[float(y.mid()) for y in x] for x in N]); val = Nf[:, 0]+SG[:, None]*(Nf[:, 1]+SG[:, None]*Nf[:, 2])
    # pieces: which quadratic is used where (any choice is valid)
    fine = np.concatenate([np.linspace(0, 2, 4001), np.linspace(2, 60, 2901)]); arg = (Nf[:, 0]+fine[:, None]*(Nf[:, 1]+fine[:, None]*Nf[:, 2])).argmin(1)
    PIE = []; lo = F(0)
    for k in range(1, len(fine)):
        if arg[k] != arg[k-1]:
            d = Nf[arg[k]]-Nf[arg[k-1]]; r = [z.real for z in np.roots(d[::-1]) if abs(z.imag) < 1e-9 and fine[k-1] <= z.real <= fine[k]]
            x = rat(r[0] if r else fine[k], 10**9); PIE.append((lo, x, int(arg[k-1]))); lo = x
    PIE.append((lo, None, int(arg[-1])))
    br = np.array([float(x[0]) for x in PIE]); mn = lambda S: (Nf[:, 0]+S[:, None]*(Nf[:, 1]+S[:, None]*Nf[:, 2])).min(1); SS = np.sort(np.concatenate([SG, br])); FF = np.concatenate([FG, br]); FFP = powers(FF); fS = mn(SS); ff = mn(FF); l = Q(s.l); base = [Q(t)**2-2*l*Q(t) for t in (t1, t2)]; Cs = [CT-b for b in base]; Cf = min(float(c.mid()) for c in Cs); smax = s.dl*RHO; stats = [0, 0.]
    def majorizes(a):
        a = [Q(x) for x in a]; c = [a[0], a[1], a[2], arb(0), a[3], arb(0), a[4]]
        for lo, hi, j in PIE:
            d = list(c); d[0] = d[0]-N[j][0]; d[1] = d[1]-N[j][1]; d[2] = d[2]-N[j][2]
            if not (bern_nonneg(d, lo, hi) if hi is not None else halfline_nonneg(d, lo, max(F(100), 2*lo))):
                if '--dbg' in sys.argv: print('maj', float(lo), hi and float(hi), [y.str(5) for y in d], [y.str(6) for y in N[j]])
                return False
        return True
    def rect(slo, shi, xlo, xhi, depth):
        stats[0] += 1
        if stats[0] > budget: return False
        rows = [(float(g), float(mom4(x)), float(mom6(x)), float(g*g/s.dl)) for g in (slo, (3*slo+shi)/4, (slo+shi)/2, (slo+3*shi)/4, shi) for x in (xlo, xhi)]
        r = lp(fS, rows, float(RHO), ff, SS, FF, FFP)
        if r is not None and r[1] < Cf-1e-6 and min(r[0][1], r[0][4]) >= 0 and majorizes(r[0]):
            a = r[0]; ok = True
            for x in (xlo, xhi):
                J = [Q(a[0]), Q(RHO*a[1]), Q(a[2]-1/s.dl), arb(0), Q(a[3]*mom4(x)), arb(0), Q(a[4]*mom6(x))]
                for C in Cs:
                    c = [-y for y in J]; c[0] = c[0]+C
                    ok = ok and bern_nonneg(c, slo, shi)
                    if '--dbg' in sys.argv and not ok: print('J', [y.str(5) for y in c])
            if ok: OUTR.append([str(slo), str(shi), str(xlo), str(xhi)]+[float(z) for z in a]); stats[1] = max(stats[1], r[1]-Cf if stats[1] else r[1]-Cf); return True
        if depth == 0:
            print('  FAIL rect', float(slo), float(shi), float(xlo), float(xhi), None if r is None else r[1]-Cf); return False
        if (shi-slo)/smax*2 > (xhi-xlo)/(1+xlo): m = (slo+shi)/2; return rect(slo, m, xlo, xhi, depth-1) and rect(m, shi, xlo, xhi, depth-1)
        m = (xlo+xhi)/2; return rect(slo, shi, xlo, m, depth-1) and rect(slo, shi, m, xhi, depth-1)
    xs = [F(0), F(3, 10), F(7, 10), F(3, 2), F(4), XMAX]; ns = 8
    ok = all(rect(smax*a/ns, smax*(a+1)/ns, xs[b], xs[b+1], 7) for a in range(ns) for b in range(5))
    used = sorted({j for *_, j in PIE}); rn = {j: k for k, j in enumerate(used)}
    fr = lambda m: [[str(x) for x in r] for r in m]
    if ok: json.dump(dict(t=q['t'], dl=str(s.dl), l=str(s.l), be=str(s.be), EV=fr(s.EV), E1=fr(s.E1), E2=fr(s.E2), nodes=[[float(RAW[j][0]), float(RAW[j][1])]+[float(z) for z in RAW[j][2]] for j in used], pieces=[[str(a), None if b is None else str(b), rn[j]] for a, b, j in PIE], rects=OUTR), open(os.path.join(os.environ['OUT'], 'kgh_%02d.json' % i), 'w'))
    print(json.dumps(dict(profile=i, worst=stats[1], used=len(used), t=q['t'], certified=bool(ok), nodes=len(N), rects=stats[0], psi0=round(float(fS[0]), 6), seconds=round(time.time()-T0, 1))), flush=True); return ok
RR = []
def cert_rho():
    """E|q| <= RHO for every equivariant quaternionic cubic chaos q with E|q|^2 = 1"""
    def go(lo, hi, dep):
        f = SG; rows = [(1., float(mom4(x)), float(mom6(x)), 0.) for x in (lo, hi)]; r = lp(f, rows, 9., FG)
        if r and r[1] < float(RHO)-1e-5:
            a = [Q(x) for x in r[0]]; a[1] = arb(0); c = [a[0], arb(-1), a[2], arb(0), a[3], arb(0), a[4]]
            # LP is run with a_1 heavily priced; re-check majorant with a_1 = 0
            if halfline_nonneg(c, F(0)) and all(a[0]+a[2]+a[3]*Q(mom4(x))+a[4]*Q(mom6(x)) <= Q(RHO) for x in (lo, hi)): RR.append([str(lo), str(hi)]+[float(r[0][z]) for z in (0, 2, 3, 4)]); return True
        return dep > 0 and go(lo, (lo+hi)/2, dep-1) and go((lo+hi)/2, hi, dep-1)
    ok = all(go(XMAX*i/12, XMAX*(i+1)/12, 9) for i in range(12)); json.dump(RR, open(os.path.join(os.environ['OUT'], 'rho.json'), 'w')); print('rho =', RHO, 'certified' if ok else 'NOT certified'); return ok
def cert_cover():
    P = DB['profiles']; t0 = F(P[0]['t'][0]); ok = bool(Q(t0)**2+Q(EPS)*Q(RHO)**2 <= CT)                 # trivial bound on [0,t0]
    ok = ok and all(F(a['t'][1]) == F(b['t'][0]) for a, b in zip(P[:-1], P[1:])); tm = 3*(2*arb.pi()).sqrt()/8  # t <= E|z|/2
    ok = ok and bool(Q(F(P[-1]['t'][1])) >= tm); print('cover of [0, tmax]', 'certified' if ok else 'NOT certified', 'tmax', tm.str(8), 'windows', len(P)); return ok
if __name__ == '__main__':
    a = sys.argv[1]; ok = cert_rho() if a == 'rho' else cert_cover() if a == 'cover' else certify(int(a)); sys.exit(0 if ok else 1)
