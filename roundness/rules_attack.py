"""End-to-end test of the rules on the real body C + unit ball, C = {x <= 0, |x| <= R}: random hard pairs, the path is built, checked to be outside, measured. Uses nothing from the checker."""
import numpy as np, sys
R=1e7; rules=[list(map(float,l.split())) for l in open(sys.argv[1])]; T=3000; t=np.linspace(0,1,T+1); kn=np.linspace(0,1,13)
def tables(r):
    H1,H2,c=r[:3]; z=r[3:]; sym=lambda v:np.r_[0,v,v[-2::-1],0]; Y=np.interp(t,kn,sym(z[:6])); A=np.interp(t,kn,np.r_[1,z[6:17],0]); G=np.interp(t,kn,sym(z[17:23])); C=np.interp(t,kn,sym(z[23:29])); s=np.maximum(1-Y*Y,0)/np.maximum(A+A[::-1]-C*H2,1e-9); return H1,H2,c,Y,s*A,G,s*C
TB=[tables(r) for r in rules]
def hull(p,q,share):
    h=np.sqrt(np.maximum(share,0)); idx=[0]; y=np.where(h>0,h,-np.inf); y[0],y[-1]=p,q
    for i in range(1,T+1):
        if y[i]==-np.inf: continue
        while len(idx)>1 and (y[idx[-1]]-y[idx[-2]])*(i-idx[-2])<=(y[i]-y[idx[-2]])*(idx[-1]-idx[-2]): idx.pop()
        idx.append(i)
    return np.interp(np.arange(T+1),idx,y[idx])
def dist(x): neg=np.minimum(x,0); return np.sqrt((np.maximum(x,0)**2).sum(-1)+np.maximum(np.linalg.norm(neg,axis=-1)-R,0)**2)
def nearest(x): neg=np.minimum(x,0); n=np.linalg.norm(neg,axis=-1,keepdims=True); return neg*np.minimum(1,R/np.maximum(n,1e-300))
def out(x): c=nearest(x); d=np.linalg.norm(x-c,axis=-1,keepdims=True); return c+(x-c)/d          # pushed to the surface
def path(p,q):                                     # last coordinate is unused: p and q are 0 there
    H=((p-q)**2).sum(); tb=next(x for x in TB if x[0]<=H<=x[1]); _,_,c,Y,A,G,C=tb; n=len(p); X=np.outer(1-t,p)+np.outer(t,q); S=np.zeros(T+1)
    f=lambda a,b: A*max(a,0)**2+A[::-1]*max(b,0)**2+G*max(a,0)*max(b,0)-C*(a-b)**2
    for i in range(n-1):
        if max(p[i],q[i])>0: X[:,i]=hull(p[i],q[i],f(p[i],q[i]))
    pn,qn=np.minimum(p,0),np.minimum(q,0); lp,lq=np.linalg.norm(pn),np.linalg.norm(qn)
    if lp>R/2: a,b=lp-R,lq-R; r=hull(a,b,f(a,b)) if max(a,b)>0 else (1-t)*a+t*b; X+=np.outer(r-(1-t)*a-t*b,pn/lp)
    X[:,-1]+=Y; return X,H
g=np.random.default_rng(int(sys.argv[2])); worst=(0,); low=9; N=0
def point(m,rim,base):
    x=np.zeros(m+2); k=g.integers(0,3); x[:m]=-np.abs(g.normal(size=m))*g.choice([.3,1,2,4])*(g.random(m)<.7); up=g.random(m)<g.choice([.2,.5]); 
    if not up.any(): up[g.integers(m)]=True
    x[:m][up]=np.abs(g.normal(size=up.sum())); s=g.random() if rim and g.random()<.7 else 0; x[:m][up]*=np.sqrt(1-s*s)/np.linalg.norm(x[:m][up]); x[m]=base
    if rim: rest=np.linalg.norm(np.minimum(x[:m],0)); x[m]=-np.sqrt((R+s)**2-rest**2) if s>0 else -(R-abs(g.normal())*3)
    return x
import time; t0=time.time()
while time.time()-t0<float(sys.argv[3]):
    m=g.integers(2,7); rim=g.random()<.5; p,q=point(m,rim,0),point(m,rim,0)
    if g.random()<.4: b=1.05+.3*g.normal(); p[:m]=0; q[:m]=0; p[0],p[1],q[0],q[1]=1,-abs(b),-abs(b),1; p[:m]+=.05*g.normal(size=m)*(np.arange(m)>1); 
    p,q=out(p),out(q); H=((p-q)**2).sum()
    if not 2.1<=H<=136: continue
    assert abs(dist(p)-1)<1e-6 and abs(dist(q)-1)<1e-6
    X,H=path(p,q); assert np.abs(X[0]-p).max()<1e-6 and np.abs(X[-1]-q).max()<1e-6; d=dist(X); low=min(low,d.min()); W=out(X); L=np.linalg.norm(np.diff(W-p,axis=0),axis=1).sum(); N+=1; v=L/np.sqrt(H)
    if v>worst[0]: worst=(v,H,p.round(2),q.round(2),rim)
print(N,"pairs; largest arc/chord on the surface",worst,"; least distance before pushing out",round(low,5))
