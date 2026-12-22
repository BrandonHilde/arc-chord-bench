"""Test each step of the proof on actual point sets on a sphere of radius R with mutual (chord) distances >= 2.
usage: check_sphere.py [seed]"""
import numpy as np, math, sys
from scipy.spatial import ConvexHull
from scipy.optimize import brentq
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
s2,s3=math.sqrt(2),math.sqrt(3); K=2/3*(2+s3); C=3*math.pi*(2-s3)/math.sqrt(69)
rho1=math.acos(11/12)
d6=lambda x: np.abs(x-np.round(x/(np.pi/3))*(np.pi/3))
t=lambda l: np.minimum(.5,.75*np.maximum(0,l-2*s2))
bound=lambda R: 2*math.pi/s3*R*R-C*R+3.6
def thin(v):
    out=np.empty((0,3))
    for p in v:
        if len(out)==0 or np.linalg.norm(out-p,axis=1).min()>=2: out=np.vstack([out,p])
    return out
def saturate(A,R):
    while True:
        h=ConvexHull(A); c=h.equations[:,:3]*R
        D=np.linalg.norm(c-A[h.simplices[:,0]],axis=1); o=np.argsort(-D); o=o[D[o]>=2]
        if len(o)==0: return A,h
        A=np.vstack([A,thin(c[o])])
def start(R,kind):
    N=int(3.55*R*R)
    if kind=='random': v=rng.normal(size=(20*N,3)); v=R*v/np.linalg.norm(v,axis=1)[:,None]
    if kind=='spiral':
        N=int(3.2*R*R); i=np.arange(N)+.5; z=1-2*i/N; ph=np.pi*(1+5**.5)*i; v=np.stack([np.sqrt(1-z*z)*np.cos(ph),np.sqrt(1-z*z)*np.sin(ph),z],1)*R
    if kind=='icosa':   # honeycomb on the 20 faces of an icosahedron, pushed out to the sphere
        g=(1+5**.5)/2; V=np.array([(0,a,b*g) for a in(1,-1) for b in(1,-1)]+[(a,b*g,0) for a in(1,-1) for b in(1,-1)]+[(b*g,0,a) for a in(1,-1) for b in(1,-1)],float)
        V/=np.linalg.norm(V[0]); F=ConvexHull(V).simplices; m=1; best=None
        while True:
            P=np.array([(i*V[a]+j*V[b]+(m-i-j)*V[c])/m for a,b,c in F for i in range(m+1) for j in range(m+1-i)]); P=P/np.linalg.norm(P,axis=1)[:,None]*R
            P=np.unique(np.round(P,9),axis=0); from scipy.spatial import cKDTree
            if cKDTree(P).query(P,k=2)[0][:,1].min()<2: break
            best=P; m+=1
        return best
    return thin(v)
def m_exact(l,R,rho):  # probability that a random circle of angular radius rho separates two points at chord distance l
    g=np.arcsin(l/(2*R)); u=(np.arange(2000)+.5)/2000*math.sin(rho); be=np.arccos(np.minimum(1,math.cos(rho)/np.sqrt(1-u*u)))
    return 2/np.pi*np.minimum(g[...,None],be).mean(-1)*math.sin(rho)
def check(A,h,R,label):
    N=len(A); F=h.simplices; P=A[F]; e=[np.linalg.norm(P[:,(i+1)%3]-P[:,(i+2)%3],axis=1) for i in range(3)]
    ang=[np.arccos(np.clip((e[(i+1)%3]**2+e[(i+2)%3]**2-e[i]**2)/(2*e[(i+1)%3]*e[(i+2)%3]),-1,1)) for i in range(3)]
    area=np.linalg.norm(np.cross(P[:,1]-P[:,0],P[:,2]-P[:,0]),axis=1)/2; rad=e[0]*e[1]*e[2]/(4*area)
    D=[d6(x) for x in ang]; cost=sum((e[(i+1)%3]+e[(i+2)%3]-e[i])*D[i] for i in range(3))/np.pi
    s=[np.where(ang[i]>np.pi/2,t(e[i]),-t(e[i])) for i in range(3)]
    ed={}
    for i in range(3):
        for f in range(len(F)): ed.setdefault(tuple(sorted((F[f,(i+1)%3],F[f,(i+2)%3]))),[]).append(s[i][f])
    r={}
    r['distances >= 2']=min(x.min() for x in e)-2
    r['circumradius < 2']=2-rad.max()
    r['faces = 2N-4']=-abs(len(F)-(2*N-4))
    r['1 price of a triangle']=(K*(area-s3+sum(s))-cost).min()
    r['2 passed on across edges']=-max(sum(v) for v in ed.values())
    r['3 surface area']=4*np.pi*R*R-area.sum()
    r['5 misalignments']=min((D[(i+1)%3]+D[(i+2)%3]-D[i]).min() for i in range(3))
    dl=2*math.asin(1/R); rho=rho1-dl; sg=math.sin(rho); Om=2*np.pi*(1-math.cos(rho))
    kap=np.full(N,2*np.pi)
    for i in range(3): np.subtract.at(kap,F[:,i],ang[i])
    r['total curvature = 4 pi']=-abs(kap.sum()-4*np.pi)
    hol=9;up=9;S=[];Ph=[]
    for _ in range(600):
        n=rng.normal(size=3); n/=np.linalg.norm(n); side=A@n>R*math.cos(rho); q=side[F]; k=q.sum(1); cut=(k==1)|(k==2); q=q[cut];k=k[cut]
        lone=np.where(k==1,q.argmax(1),(~q).argmax(1)); a=np.stack([x[cut] for x in ang],1)[np.arange(len(k)),lone]
        Phi=kap[side].sum(); Sd=d6(a).sum(); hol=min(hol,Sd-d6(Phi)); up=min(up,np.pi/6-Phi); S.append(Sd); Ph.append(Phi)
    r['4 turning around a circle']=hol
    r['6 curvature inside <= 30 deg']=up
    mm=[m_exact(x,R,rho) for x in e]; ex=sum(.5*(mm[(i+1)%3]+mm[(i+2)%3]-mm[i])*D[i] for i in range(3)).sum()
    r['7 average over circles']=sg/(2*R)*cost.sum()-ex
    r['8 average curvature']=ex-Om
    r['9 total']=cost.sum()-4*np.pi*R*math.tan(rho/2)
    r['bound']=bound(R)-N
    bad=[k for k,v in r.items() if v<-1e-7]
    print(f"{label:28s} N={N:5d} bound={bound(R):8.1f} average {np.mean(S):.3f} (exact {ex:.3f}) curvature {np.mean(Ph):.4f} (exact {Om:.4f}) ->", 'all steps hold' if not bad else 'FAILS: '+', '.join(bad),flush=True)
    return r,bad
if __name__=='__main__':
    ok=0;tot=0;mn={}
    for R in (6,9,14,22,35):
        for k in ('random','spiral','icosa'):
            A,h=saturate(start(R,k),R); r,b=check(A,h,R,f'R={R} {k}'); tot+=1; ok+=not b
            for x,y in r.items(): mn[x]=min(mn.get(x,9e9),y)
    print('\nsets where every step holds:',ok,'of',tot); print('smallest margin per step:'); [print('  %-32s %.4g'%z) for z in mn.items()]
    print('\nnegative controls (1 and 2 must fail):')
    A,h=saturate(start(14,'spiral'),14); check(A,h,14,'control 0: unchanged set')
    B=A*.8; hB=ConvexHull(B); check(B,hB,14*.8,'control 1: too close')
    B=A[A[:,2]<10]; check(B,ConvexHull(B),14,'control 2: hole left open')
    ft=lambda N: math.sqrt(4-1/math.sin(math.pi*N/(6*(N-2)))**2)
    print('\nfirst N where the bound is below Fejes Toth (1943):'); 
    f=lambda N: bound(2/ft(N))-N
    n=next(n for n in range(13,5000) if f(n)<0 and f(n+1)<0); print('  N =',n); 
    for N in (100,500,1000,2000,5000,10000,100000): print('  N=%6d: at the largest distance the 1943 bound allows, the new bound allows %.1f points (%+.1f)'%(N,bound(2/ft(N)),bound(2/ft(N))-N))
