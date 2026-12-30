"""Fast float dual: Newton for Psi(s), envelope gradients, SLSQP over the 7 profile parameters."""
import sys, time, numpy as np
import kgh_fiber as K
from scipy.optimize import minimize, linprog
def setup(nr=26,nf=20,rm=7.0):
    K.A_,K.P_,K.W_=K.quad(nr,nf,rm); K.Q=len(K.W_)
    ev=lambda d:sum(float(c)*K.A_**i*K.P_**j for (i,j),c in d.items()) if d else np.zeros(K.Q)
    K.GF=[np.array([[ev(K.G[s][i][j])/(K.nr[s][i]*K.nr[s][j]) for j in range(len(K.SEC[s]))] for i in range(len(K.SEC[s]))]) for s in range(3)]
    def pair(f):
        e=lambda p:sum((float(c)*K.A_**k[0]*K.P_**k[1] for k,c in p.items() if k[2]==k[3]==0),np.zeros(K.Q)); return np.array([e(f[0]),e(f[1])])
    K.B0=np.array([pair(f)/n for f,n in zip(K.sec0,K.nr[0])]); K.r2=K.A_**2+K.P_**2; K.Zp=np.array([K.A_,K.P_])
    global GW,B,BW,W
    W=K.W_; B=K.B0.reshape(6,-1); BW=B*np.tile(W,2)
    GW=[(g*W).reshape(len(g)**2,-1) for g in K.GF]
setup()
KM=(1,3,9); MARG=.002
SN=np.array([0,.1,.2,.3,.42,.56,.75,1.1])
def psi_all(p,eps):
    dl,kap,th,k1,k2,l,be,ks=p; EV,E1,E2=K.mats(eps,dl,kap,th,k1,k2)
    M=[K.bd(EV,E1,eps),K.bd(EV,E2,eps,eps,eps),K.bd(eps,eps)]; Mi=np.linalg.inv(M[0]); LL=[np.linalg.cholesky(m) for m in M]
    L=(K.Zp/2*(l+be*(K.r2-6))).ravel(); Q=K.Q; e=np.zeros(2*Q); e[:Q]=1; P=[]; mins=[]; info=[]; ks0=ks
    for ks in (ks0*k_ for k_ in KM):
     v=np.array([.02,.02,.02,0,0,0.])
     for s in SN:
         ok=False
         for k in range(25):
             b=s*e+v@B; up=b+L; um=b-L
             wp=np.sqrt(up[:Q]**2+up[Q:]**2+ks*ks); wm=np.sqrt(um[:Q]**2+um[Q:]**2+ks*ks)
             g=BW@(up/np.tile(wp,2)+um/np.tile(wm,2))/2-Mi@v
             iw=(1/wp+1/wm)/2; D=Mi-(GW[0]@iw).reshape(6,6)
             if np.abs(g).max()<1e-8: break
             if np.linalg.eigvalsh(D)[0]>1e-4 and k>1:   # MM step through D (monotone for the dual)
                 # true Hessian for Newton: subtract radial part
                 hp=B*np.tile(1/wp,2); H=Mi.copy()
                 for u,w_ in ((up,wp),(um,wm)):
                     n=u/np.tile(w_,2); T=(B[:,:Q]*n[Q:]-B[:,Q:]*n[:Q]); H-=(T*(W/w_)/2)@T.T; T=(B[:,:Q]*0+B[:,:Q]*n[:Q]+B[:,Q:]*n[Q:]); nn=(n[:Q]**2+n[Q:]**2); H-=(T*(W/w_)/2*(1-nn)/np.maximum(nn,1e-30))@T.T
                 v=v+(np.linalg.solve(H,g) if np.linalg.eigvalsh(H)[0]>1e-4 else M[0]@g)
             else: v=v+M[0]@g
         lp,lm=1/wp,1/wm; LL2=(L[:Q]**2+L[Q:]**2)
         C0=(W*(wp+wm)).sum()/2+(W*LL2*iw).sum(); C1=(W*L[:Q]*(lp-lm)).sum(); C2=(W*iw).sum()
         b0=BW@(L*np.tile(lp-lm,2))/2; b1=(BW[:,:Q]@iw); D0=np.linalg.solve(D,b0); D1=np.linalg.solve(D,b1)
         P.append((C0+b0@D0,C1+2*b0@D1,C2+b1@D1))
         mn=([np.linalg.eigvalsh(np.eye(len(M[t]))-LL[t].T@(GW[t]@iw).reshape(len(M[t]),-1)@LL[t])[0] for t in range(3)])
         if min(mn)<MARG: P.pop()
         else: info.append((s,ks,v.copy(),min(mn)))
    if not P: P=[(9.,0,9.)]
    return np.array(P),info
x,w=np.polynomial.legendre.leggauss(40); g_=(x+1)*2.6; gw=w*g_**3*np.exp(-2*g_*g_); gw/=gw.sum()
def ext(P,s): s=np.asarray(s); return (P[:,0]+s[...,None]*(P[:,1]+s[...,None]*P[:,2])).min(-1)
SIG=np.linspace(0,1,81)
def gaussval(P,dl):
    sg=SIG*dl; V=(ext(P,np.outer(sg,g_))*gw).sum(1)-sg**2/dl; i=V.argmax(); return V[i],sg[i]
_c={}
def ev(p,eps):
    k=(tuple(p),eps)
    if k not in _c:
        if len(_c)>200: _c.clear()
        _c[k]=psi_all(p,eps)
    return _c[k]
def obj(p,eps,t):
    P,m=ev(p,eps); l,be=p[5:7]; return t*t-2*l*t+12*be*be/eps+gaussval(P,p[0])[0]
def run(eps,t,p0):
    bnd=[(.03,eps-.005),(1e-4,3),(-3.2,3.2),(-3,3),(-3,3),(0,1.3),(-.3,.3),(1e-4,.6)]
    o=minimize(obj,p0,args=(eps,t),method='SLSQP',bounds=bnd,options=dict(maxiter=60,ftol=1e-7,eps=1e-6)); return o.x,o.fun,0
S_=np.concatenate([np.linspace(0,1.2,61),np.linspace(1.3,4,28)])/.3; S6=1+S_**6
def lpval(P,sg,x,rho=.986):
    f=ext(P,S_*.3); m=1.5+x*x/2; n6=6*m-6+13.6*x**3; q=sg/.3
    A=-np.array([S_**0,S_,S_**2,S_**4,S_**6]).T; r=linprog([1,rho*q,q*q,m*q**4,n6*q**6],A_ub=A/S6[:,None],b_ub=-(f-f[0])/S6,bounds=[(None,None),(0,None),(None,None),(None,None),(0,None)],method='highs')
    return r.fun+f[0] if r.status==0 else 9.
def momval(P,dl):
    best=(ext(P,0.),0,0)
    for sg in np.linspace(.05,1,14)*dl*.986:
        for x in (0,.08,.2,.35,.55,.8,1.3,3,6.7):
            v=lpval(P,sg,x)-sg**2/dl
            if v>best[0]: best=(v,sg,x)
    return best
if __name__=='__main__':
    eps=float(sys.argv[1]); t=float(sys.argv[2]); T0=time.time(); best=None; rng=np.random.default_rng(int(t*1000))
    print('one eval',end=' '); psi_all(np.array([.35,.1,.3,.05,.05,.94,.06,.02]),eps); print(round(time.time()-T0,3))
    n=0
    TL=float(sys.argv[3]) if len(sys.argv)>3 else 40
    while time.time()-T0<TL:
        p0=np.array([.7,.25,.53,.17,.2,.94*t,.055,.02]) if n==0 else np.array([rng.uniform(.1,.6),rng.uniform(.02,.5),rng.uniform(-3,3),rng.uniform(-.2,.2),rng.uniform(-.2,.2),t*rng.uniform(.7,1.1),rng.uniform(.03,.07),rng.uniform(0,.2)])
        n+=1
        try: p,f,c=run(eps,t,p0)
        except np.linalg.LinAlgError: continue
        if c>-1e-3 and (best is None or f<best[0]): best=(f,p,c)
    if best is None: print('t',t,'no feasible',n); sys.exit()
    f,p,c=best; P,m=psi_all(p,eps); l,be=p[5:7]; mv=momval(P,p[0])
    print('eps',eps,'t',t,'starts',n,'gauss %.5f K %.5f'%(f,1/f),'minD %.3f'%c,'moment %.5f K %.5f'%(t*t-2*l*t+12*be*be/eps+mv[0],1/(t*t-2*l*t+12*be*be/eps+mv[0])),'at',np.round(mv[1:],3),'sg*',round(gaussval(P,p[0])[1],3),'p',np.round(p,4).tolist())
