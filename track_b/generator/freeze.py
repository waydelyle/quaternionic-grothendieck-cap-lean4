#!/usr/bin/env python3
"""UNTRUSTED.  Collects the output of run.sh and the Theorem 5 dual data into ../data/*.json.   usage: freeze.py OUTDIR"""
import sys, json, os, glob
from fractions import Fraction as F
import numpy as np
O = sys.argv[1]; H = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(H, '..', 'data')
def dump(name, d):
    # one record per line, so that the files can be read and diffed
    def fmt(v, ind):
        if isinstance(v, dict): return '{\n'+',\n'.join(' '*(ind+1)+json.dumps(k)+': '+fmt(x, ind+1) for k, x in v.items())+'\n'+' '*ind+'}'
        if isinstance(v, list) and v and isinstance(v[0], (list, dict)): return '[\n'+',\n'.join(' '*(ind+1)+(fmt(x, ind+1) if isinstance(x, dict) else json.dumps(x)) for x in v)+'\n'+' '*ind+']'
        return json.dumps(v)
    open(os.path.join(D, name), 'w').write(fmt(d, 0)+'\n')
dump('KGH.json', dict(K_target='12106/10000', eps='4/5', rho='982/1000', x_max='949/100', kappa_constant='337/5', t_trivial='23/100', grid=dict(A='26/5', na=208, nr=104),
     rho_cells=json.load(open(O+'/rho.json')), windows=[json.load(open(f)) for f in sorted(glob.glob(O+'/kgh_*.json'))]))
for n, K, c in ((32, '11142/10000', '59/100'), (42, '1164/1000', '46/100')):
    C = sum((json.load(open(O+'/K%d_%d.json' % (n, k))) for k in range(3)), []); C.sort(key=lambda r: [F(z) for z in r[:4]]); dump('K%d.json' % n, dict(K_target=K, c=c, NU=56, NP=56, cells=C))
r1 = json.load(open(os.path.join(H, 'cert_real_data.json'))); fl = {'3->2': '1.10664751', '4->2': '1.15796316', '5->2': '1.19418171', '6->2': '1.21922752', '4->3': '1.05752393', 'inf->2': '1.35473514', 'inf->3': '1.25086816', 'inf->4': '1.19594143', 'inf->8': '1.10681164'}
dump('theorem5.json', {k: dict(K_target=fl[k], data=r1[k]['data']) for k in fl})
# Theorem 6: float search for (tm, sigma, kappa) on each cell
def thm6(eps, NC, tau0, n=4):
    x, w = np.polynomial.legendre.leggauss(200); r = (x+1)*6; W = w*r**3*np.exp(-r*r/2); W /= W.sum(); ef = float(eps); al = (W*r).sum()/4; w1 = 4*al*al; w3 = w1/12
    R2 = [r**2/4, r**4/24, (r*r-4)**2/8, r**6/192, r*r*(r*r-6)**2/48]; pf = lambda t, s: al*r*(t+ef*s*(r*r-6)/12)
    def lmi(tm, tl, s, k):
        nu = np.sqrt(pf(tm, s)**2+k*k); q = pf(tl, s) if tl >= ef*s/2 else 0*r
        return max([ef*(W*g/nu).sum() for g in R2]+[ef*(.75*(W/nu).sum()+(W/(nu+q*q/nu)).sum()/4)])
    def val(tm, t, s, k): p = pf(t, s); nu = np.sqrt(pf(tm, s)**2+k*k); return (W*(nu+p*p/nu)).sum()-w1*t*t+ef*w3*s*s
    ed = [tau0*(1-(1-F(i, NC))**2) for i in range(NC+1)]; rows = []
    for tl, th in zip(ed[:-1], ed[1:]):
        a, b = float(tl), float(th); best = (9,)
        for tm in (b, (a+b)/2):
            for s in np.arange(0, 1.0001, .05):
                lo, hi = 1e-6, 1.
                if lmi(tm, a, s, lo) > 1-1e-5:
                    for _ in range(14):
                        m = (lo+hi)/2
                        if lmi(tm, a, s, m) <= 1-1e-5: hi = m
                        else: lo = m
                else: hi = 1e-6
                v = max(val(tm, a, s, hi), val(tm, b, s, hi), val(tm, (a+b)/2, s, hi))
                if v < best[0]: best = (v, tm, s, hi)
        rows.append([str(tl), str(th)]+[str(F(float(z)).limit_denominator(10**7)) for z in best[1:]])
    return dict(eps=str(eps), tau0=str(tau0), cells=rows)
a = thm6(F(69, 100), 80, F(977, 1000)); a['K_target'] = '1.20081536'; b = dict(eps='2/3', tau0='707/1000', cells=[['0', '707/1000', '707/1000', '1/2', '1959/5000']], K_target='1.19834310'); dump('theorem6.json', dict(main=a, one_cell=b))
