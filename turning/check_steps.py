"""Test every step of PROOF.md on actual packings (ordinary floating point; a test, not a proof).

    python check_steps.py 1 hex            honeycomb packings at random angles, filled until nothing fits
    python check_steps.py 1 ring           full rings on the wall, honeycomb inside
    python check_steps.py 1 random         circles dropped at random until nothing fits
    python check_steps.py 1 rec FILE...    Packomania coordinate files (cci<n>.txt), not included here

Columns: missed = wall triangles not reached from the hull; bad = leaves whose inner triangle has
circumradius >= 2; both must be 0. turn must be 1, min psi > 0, tilt at most 60 degrees + O(1/b), and
bJ - O(1) <= cost <= K*waste + O(1).
"""
import numpy as np, sys
from scipy.spatial import Delaunay, cKDTree
s3=np.sqrt(3); s2=np.sqrt(2); K=(2/3)*(2+s3); P6=np.pi/3
def dist(x): r=np.mod(x,P6); return np.minimum(r,P6-r)
def saturate(X,b,rng):
    X=[tuple(p) for p in X]
    while True:
        P=np.array(X).reshape(-1,2); C=[]
        if len(P)==0: X.append((0.,0.)); continue
        tr=cKDTree(P)
        for i,j in tr.query_pairs(4.0):
            d=P[j]-P[i]; L=np.hypot(*d); h=np.sqrt(max(0,4-L*L/4)); m=(P[i]+P[j])/2; nrm=np.array([-d[1],d[0]])/L
            C+= [m+h*nrm,m-h*nrm]
        r=np.hypot(P[:,0],P[:,1]); ok=(r>b-2)&(r>1e-9)
        cs=(b*b+r[ok]**2-4)/(2*b*r[ok]); ph=np.arctan2(P[ok,1],P[ok,0]); dl=np.arccos(np.clip(cs,-1,1))
        C+= [b*np.array([np.cos(a),np.sin(a)]) for a in np.concatenate([ph+dl,ph-dl])]
        C=np.array(C); C=C[np.hypot(C[:,0],C[:,1])<=b+1e-10]; dd,_=tr.query(C); C=C[dd>=2-1e-10]
        if len(C)==0: return P
        rng.shuffle(C)
        new=[]
        for c in C:
            if all(np.hypot(*(c-q))>=2-1e-10 for q in new): new.append(c)
        X+= [tuple(c) for c in new]
def analyse(X,b,name):
    n=len(X); D=Delaunay(X); T=D.simplices; NB=D.neighbors
    A,B,C=X[T[:,0]],X[T[:,1]],X[T[:,2]]
    a=np.hypot(*(B-C).T); bb=np.hypot(*(A-C).T); c=np.hypot(*(A-B).T); L=np.stack([a,bb,c],1)
    ar=np.abs((B[:,0]-A[:,0])*(C[:,1]-A[:,1])-(B[:,1]-A[:,1])*(C[:,0]-A[:,0]))/2
    keep=ar>1e-7; R=a*bb*c/(4*np.maximum(ar,1e-300))
    ang=np.stack([np.arccos(np.clip((bb**2+c**2-a**2)/(2*bb*c),-1,1)),np.arccos(np.clip((a**2+c**2-bb**2)/(2*a*c),-1,1)),np.arccos(np.clip((a**2+bb**2-c**2)/(2*a*bb),-1,1))],1)
    bd=R>=2-1e-7                               # boundary triangles (circumradius >= 2)
    # leaf edges: walk from each hull edge inwards through boundary triangles
    leaves=[]
    seen=np.zeros(len(T),bool)
    def walk(t,k):                             # edge opposite vertex k of triangle t, outer side is outside t
        st=[(t,k,None)]
        while st:
            t,k,wit=st.pop(); u,v=T[t][(k+1)%3],T[t][(k+2)%3]
            if bd[t] and L[t].argmax()==k:
                seen[t]=True
                for m in range(3):
                    if m!=k:
                        q=NB[t][m]
                        if q<0: leaves.append((*(T[t][[(m+1)%3,(m+2)%3]]),None)); continue
                        km=[i for i in range(3) if NB[q][i]==t][0]; st.append((q,km,t))
            else: leaves.append((u,v,wit if wit is not None else -1,t))
    for t,k in zip(*np.where(NB<0)): walk(t,k)
    miss=int((bd&~seen).sum()); bad=sum(1 for l in leaves if l[2] is None or bd[l[3]])
    P=[];
    for l in leaves:
        x,y=X[l[0]],X[l[1]]
        if x[0]*y[1]-x[1]*y[0]<0: x,y=y,x
        P.append((x,y))
    P=np.array(P); x,y=P[:,0],P[:,1]
    cr=x[:,0]*y[:,1]-x[:,1]*y[:,0]; psi=np.arctan2(cr,(x*y).sum(1)); el=np.hypot(*(y-x).T)
    mid=(x+y)/2; tilt=np.arctan2(y[:,1]-x[:,1],y[:,0]-x[:,0])-np.arctan2(mid[:,1],mid[:,0])-np.pi/2; tilt=np.mod(tilt+np.pi,2*np.pi)-np.pi
    inn=~bd; Tn=int(inn.sum()); E=(ar[inn]-s3).sum(); G=(.5*b*b*psi-.5*cr+s3/2*b*psi-s3)
    ident=1+np.pi*b*b/(2*s3)+np.pi*b/2-(G.sum()+E)/(2*s3)-n
    cost=sum(((L[inn].sum(1)-2*L[inn][:,k])*dist(ang[inn][:,k])).sum() for k in range(3))/np.pi+(2/np.pi*el*dist(tilt)).sum()
    J=4*(s3-s2)*(s2-1); waste=(G.sum()+E)
    print(f"{name:22s} n={n:5d} b={b:6.2f} c={(n-1-np.pi*b*b/(2*s3))/b:6.3f} | missed {miss} bad {bad} turn/2pi {psi.sum()/2/np.pi:.6f} min psi*b {psi.min()*b:.3f} max tilt {np.degrees(abs(tilt).max()):.2f} identity err {ident:+.1e} | bJ={b*J:6.2f} <= cost={cost:7.2f} <= K*waste={K*waste:7.2f}")
    return b*J,cost,K*waste
if __name__=="__main__":
    seed=int(sys.argv[1]); kind=sys.argv[2]; rng=np.random.default_rng(seed)
    if kind=="rec":
        for f in sys.argv[3:]:
            M=np.array([[float(v) for v in l.split()[1:3]] for l in open(f) if len(l.split())>=3 and l[0]!='#']); n=len(M)
            d,_=cKDTree(M).query(M,k=2); M=M*2/d[:,1].min(); b=np.hypot(*M.T).max(); Y=saturate(M,b,rng); analyse(Y,b,f"record {n}+{len(Y)-n}")
    for b in ([10.3,20.7,33.1] if kind!="rec" else []):
        for rep in range(3):
            if kind=="hex":
                th,sx,sy=rng.uniform(0,P6),*rng.uniform(0,2,2); k=np.arange(-60,61); i,j=np.meshgrid(k,k); Z=np.stack([2*i+j+sx,s3*j+sy],-1).reshape(-1,2)
                Z=Z@np.array([[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]]); Z=Z[np.hypot(*Z.T)<=b]
            elif kind=="ring":            # full rings on the wall going in, honeycomb inside
                Z=[];r=b
                for _ in range(rep+1): m=int(np.pi/np.arcsin(1/r)); Z+=[(r*np.cos(2*np.pi*q/m),r*np.sin(2*np.pi*q/m)) for q in range(m)]; r-=2
                k=np.arange(-60,61); i,j=np.meshgrid(k,k); H=np.stack([2*i+j,s3*j],-1).reshape(-1,2); H=H[np.hypot(*H.T)<=r]; Z=np.vstack([np.array(Z),H])
            else:
                Z=[]
                for _ in range(int(3*b*b)):
                    q=rng.uniform(-b,b,2)
                    if np.hypot(*q)<=b and all((q[0]-w[0])**2+(q[1]-w[1])**2>=4 for w in Z): Z.append(tuple(q))
            analyse(saturate(np.array(Z),b,rng),b,kind)
