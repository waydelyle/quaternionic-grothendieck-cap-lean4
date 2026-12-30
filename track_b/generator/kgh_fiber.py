"""Float model of the quaternionic fibre dual (port of Section 8/9 of arXiv:2609.25462 to H).
x=(z,w), z in H. Norm: P1 h = t z/2.  Sectors under SO(3): spin0 (6), spin1 (8), spin2 (2).
Exact polynomial Gram data: functions H -> H as 4-vectors of polynomials in (a,y1,y2,y3), averaged over the y-sphere."""
from fractions import Fraction as F
from collections import defaultdict
import numpy as np, math
# ---- exact polynomial layer
class Pol(dict):
    def __add__(s,o): r=defaultdict(F); [r.__setitem__(k,r[k]+v) for k,v in list(s.items())+list(o.items())]; return Pol({k:v for k,v in r.items() if v})
    def __mul__(s,o):
        if not isinstance(o,Pol): return Pol({k:v*F(o) for k,v in s.items() if F(o)})
        r=defaultdict(F)
        for k,v in s.items():
            for l,u in o.items(): r[tuple(i+j for i,j in zip(k,l))]+=v*u
        return Pol({k:v for k,v in r.items() if v})
def C(c): return Pol({(0,0,0,0):F(c)}) if c else Pol()
X=[Pol({tuple(int(i==j) for j in range(4)):F(1)}) for i in range(4)]
def qm(p,q):
    a,b,c,d=p; e,f,g,h=q; m=lambda x,y,s=1:(x*y)*s
    S=lambda *t:__import__('functools').reduce(lambda x,y:x+y,t)
    return [S(m(a,e),m(b,f,-1),m(c,g,-1),m(d,h,-1)),S(m(a,f),m(b,e),m(c,h),m(d,g,-1)),S(m(a,g),m(b,h,-1),m(c,e),m(d,f)),S(m(a,h),m(b,g),m(c,f,-1),m(d,e))]
def lin(*t): # sum coeff*vec
    o=[Pol()]*4
    for c,v in t: o=[x+y*(c if isinstance(c,Pol) else F(c)) for x,y in zip(o,v)]
    return o
one=[C(1),C(0),C(0),C(0)]; u=lambda i:[C(int(i==j)) for j in range(4)]
Z=X; Zb=[X[0],X[1]*-1,X[2]*-1,X[3]*-1]; R2=X[0]*X[0]+X[1]*X[1]+X[2]*X[2]+X[3]*X[3]
def dfact(n): return 1 if n<=0 else n*dfact(n-2)
def sph(p): # average over y-sphere -> {(i,j):c} for a^i rho^j
    o=defaultdict(F)
    for (i,b,c,d),v in p.items():
        if b%2 or c%2 or d%2: continue
        s=b+c+d; o[(i,s)]+=v*F(dfact(b-1)*dfact(c-1)*dfact(d-1),dfact(s+1))
    return {k:v for k,v in o.items() if v}
def ip(f,g):
    s=Pol()
    for x,y in zip(f,g): s=s+x*y
    return s
def gm(p): # full Gaussian mean of poly in 4 vars
    return sum((v*math.prod(dfact(e-1) if e%2==0 else 0 for e in k) for k,v in p.items()),F(0))
def orth(f,L):
    for g in L: f=lin((1,f),(-gm(ip(f,g))/gm(ip(g,g)),g))
    return f
def vecfam(v,comp): # (1, A, B) copies: v constant unit vector index comp
    return [v, lin((R2+C(-4),v)), lin((X[comp],Z),(R2*F(-1,4),v))]
H3=R2+C(-6)
sec0=vecfam(one,0)+[Z,lin((H3,Z)),[X[0]*3,X[1]*-1,X[2]*-1,X[3]*-1]]
i_,j_,k_=u(1),u(2),u(3)
zi=qm(Z,i_); V1=vecfam(i_,1)
p1=qm(qm(Z,i_),Zb); p2=lin((1,qm(qm(qm(Z,j_),Zb),k_)),(-1,qm(qm(qm(Z,k_),Zb),j_)))
e1=orth(p2,V1); 
if gm(ip(e1,e1))==0: e1=orth(p1,V1)
sec1=V1+[zi,lin((H3,zi)),e1,lin((X[1],one),(X[0],i_)),qm(i_,Z)]
g1=lin((1,qm(qm(qm(Z,j_),Zb),k_)),(1,qm(qm(qm(Z,k_),Zb),j_)))
sec2=[g1,lin((X[2],k_),(X[3],j_))]
SEC=[sec0,sec1,sec2]
def gram(S): return [[sph(ip(f,g)) for g in S] for f in S]
G=[gram(S) for S in SEC]; NRM=[[gm(ip(f,f)) for f in S] for S in SEC]
for S in SEC:  # orthogonality check
    for a in range(len(S)):
        for b in range(a): assert gm(ip(S[a],S[b]))==0,(a,b)
LIN=[sph(ip(Z,f)) for f in sec0], [sph(ip(lin((H3,Z)),f)) for f in sec0], [sph(ip(one,f)) for f in sec0]
if __name__=='__main__': print(NRM); print(p1 and gm(ip(orth(p1,V1),orth(p1,V1))), gm(ip(orth(p1,V1+[e1]),orth(p1,V1+[e1]))))
# ---- float layer
def quad(nr=48,nf=36,rm=8.5):
    x,w=np.polynomial.legendre.leggauss(nr); r=(x+1)*rm/2; wr=w*r**3*np.exp(-r*r/2)
    y,v=np.polynomial.legendre.leggauss(nf); f=(y+1)*np.pi/2; wf=v*np.sin(f)**2
    a=np.outer(r,np.cos(f)).ravel(); p=np.outer(r,np.sin(f)).ravel(); W=np.outer(wr,wf).ravel(); return a,p,W/W.sum()
A_,P_,W_=quad(); Q=len(W_)
ev=lambda d:sum(float(c)*A_**i*P_**j for (i,j),c in d.items()) if d else np.zeros(Q)
nr=[np.sqrt(np.array([float(x) for x in N])) for N in NRM]
GF=[np.array([[ev(G[s][i][j])/(nr[s][i]*nr[s][j]) for j in range(len(SEC[s]))] for i in range(len(SEC[s]))]) for s in range(3)]
# spin-0 functions as (real, radial-imag) pairs
def pair(f): # evaluate on y=(rho,0,0)
    e=lambda p:sum((float(c)*A_**k[0]*P_**k[1] for k,c in p.items() if k[2]==k[3]==0),np.zeros(Q)); return np.array([e(f[0]),e(f[1])])
B0=np.array([pair(f)/n for f,n in zip(sec0,nr[0])])   # 6x2xQ
r2=A_**2+P_**2; Zp=np.array([A_,P_])
def mats(eps,dl,kap,th,k1,k2):
    e=eps-dl+kap; Y=eps*kap*(1+e)/(1+eps-dl); y=np.sqrt(Y)*np.array([np.cos(th),np.sin(th)])
    EV=np.zeros((3,3)); EV[0,0]=e; EV[0,1:]=EV[1:,0]=y; EV[1:,1:]=eps*np.eye(2)+np.outer(y,y)/(1+e)
    def er(k,sg):
        e1=eps+k; Y=eps*k*(1+e1)/(1+eps); y=sg*np.sqrt(Y); return np.array([[e1,y],[y,eps+Y/(1+e1)]])
    return EV,er(abs(k1),np.sign(k1)),er(abs(k2),np.sign(k2))
def bd(*b):
    n=sum(len(np.atleast_2d(x)) for x in b); M=np.zeros((n,n)); i=0
    for x in b: x=np.atleast_2d(x); M[i:i+len(x),i:i+len(x)]=x; i+=len(x)
    return M
def Psi(s,eps,p,v0=None,it=400,full=False):
    """returns F(v*), slope, min eig of D per sector"""
    dl,kap,th,k1,k2,l,be=p; EV,E1,E2=mats(eps,dl,kap,th,k1,k2)
    M=[bd(EV,E1,eps),bd(EV,E2,eps,eps,eps),bd(eps,eps)]
    L=Zp/2*(l+be*(r2-6)); Mi=np.linalg.inv(M[0]); s1=np.zeros((2,Q)); s1[0]=s
    v=np.zeros(6) if v0 is None else v0.copy(); v=v+1e-3*np.array([1,1,1,1,1,1.]) 
    def Fv(v,g=False):
        b=s1+np.einsum('i,ikq->kq',v,B0); up=b+L; um=b-L; wp=np.sqrt((up**2).sum(0))+1e-12; wm=np.sqrt((um**2).sum(0))+1e-12
        return b,up,um,wp,wm
    for k in range(it):
        b,up,um,wp,wm=Fv(v); gr=np.einsum('ikq,kq,q->i',B0,(up/wp+um/wm),W_)/2
        vn=M[0]@gr
        # Newton-like step through D when D is PD
        iw=(1/wp+1/wm)/2; D=Mi-np.einsum('ijq,q->ij',GF[0],iw*W_)
        bb=np.einsum('ikq,kq,q->i',B0,(s1+L)/wp+(s1-L)/wm,W_)/2
        if k>5 and np.linalg.eigvalsh(D)[0]>1e-3: vn=np.linalg.solve(D,bb)
        d=np.abs(vn-v).max(); v=vn
        if d<1e-11: break
    b,up,um,wp,wm=Fv(v); val=((wp+wm)*W_).sum()-v@Mi@v
    iw=(1/wp+1/wm)/2; mn=[np.linalg.eigvalsh(np.eye(len(M[t]))-np.linalg.cholesky(M[t]).T@np.einsum('ijq,q->ij',GF[t],iw*W_)@np.linalg.cholesky(M[t]))[0] for t in range(3)]
    return val,v,mn,d
