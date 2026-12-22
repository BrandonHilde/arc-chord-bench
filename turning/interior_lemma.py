"""Rigorous check of the interior lemma with interval arithmetic (mpmath.iv, outward rounding).
Triangle: smallest angle C = pi/3-u, B = C+1.5*s*u, A = pi-B-C, shortest side c = 2+r*(4 sin C-2).
(u,s,r) in [0,pi/6]x[0,1]x[0,1] is exactly: all sides >= 2, circumradius <= 2, A>=B>=C.
Claim F = area - sqrt3 - cost/K + (t(a) if A>90 else -t(a)) - t(b) - t(c) >= 0."""
import sys, time
from fractions import Fraction
from multiprocessing import Pool
from mpmath import iv, mpf
iv.prec=60
PI=iv.pi; S3=iv.sqrt(3); S2=iv.sqrt(2); K=iv.mpf(2)/3*(2+S3); PK=PI*K; q34=iv.mpf(3)/4; HALF=iv.mpf(1)/2
def hull(x,y): return iv.mpf([min(x.a,y.a),max(x.b,y.b)])
def t(l):
    f=lambda z: max(mpf(0),z)
    v=q34*(l-2*S2); lo=min(max(mpf(0),v.a),mpf('0.5')); hi=min(max(mpf(0),v.b),mpf('0.5')); return iv.mpf([lo,hi])
def ab(x):
    if x.a>=0: return x
    if x.b<=0: return -x
    return iv.mpf([0,max(-x.a,x.b)])
P6=PI/6
def dist(x):      # distance to 60 or 120 degrees etc. for x in [30,120] degrees
    y=ab(x-PI/3); z=ab(2*PI/3-x)
    return iv.mpf([max(mpf(0),min(y.a,z.a)),min(y.b,z.b,P6.b)])
def I(lo,hi): return iv.mpf([lo,hi])
def geom(u,s,r):
    C=PI/3-u; B=C+u*s*3/2; A=PI/3+u*(2-s*3/2)
    sA,sB,sC=iv.sin(A),iv.sin(B),iv.sin(C); c=2+r*(4*sC-2)
    c=I(max(c.a,mpf(2)),c.b)
    return A,B,C,sA,sB,sC,c
def near0(u,s,r):
    """u small: area(c,u,s) >= sqrt3/4 c^2 + u*inf(d area/du); all else linear in u."""
    U=I(0,u.b); A,B,C,sA,sB,sC,c=geom(U,s,r)
    cA,cB,cC=iv.cos(A),iv.cos(B),iv.cos(C); kA=2-s*3/2; kB=s*3/2-1
    d=c*c/2*(kA*cA*sB/sC+kB*sA*cB/sC+sA*sB*cC/(sC*sC))
    a=c*sA/sC; b=c*sB/sC
    if a.b>=(2*S2).a or A.b>(PI/2).a: return False
    w=((b+c-a)*kA+(a+c-b)*ab(kB)+(a+b-c))/PK
    return (d-w).a>0
def nearR(A,w,c):
    """near the half-square (2sqrt2,2,2): signs of the partial derivatives in (c,A,w), B=(pi-A)/2+w, C=(pi-A)/2-w"""
    B=(PI-A)/2+w; C=(PI-A)/2-w; sA,cA,sB,cB,sC,cC=iv.sin(A),iv.cos(A),iv.sin(B),iv.cos(B),iv.sin(C),iv.cos(C)
    a=c*sA/sC; b=c*sB/sC
    aA=c*(cA/sC+sA*cC/(2*sC*sC)); aw=c*sA*cC/(sC*sC); bA=c*(-cB/(2*sC)+sB*cC/(2*sC*sC)); bw=c*(cB/sC+sB*cC/(sC*sC))
    ar=c*b*sA/2; arA=c*(bA*sA+b*cA)/2; arw=c*bw*sA/2
    out=[]
    for ob in (0,1):
        dA=(2*PI/3-A) if ob else (A-PI/3); gA=-1 if ob else 1; dB=PI/3-B; dC=PI/3-C
        mA,mB,mC=b+c-a,a+c-b,a+b-c
        cost_A=(bA-aA)*dA+mA*gA+(aA-bA)*dB+mB*HALF+(aA+bA)*dC+mC*HALF
        cost_w=(bw-aw)*dA+(aw-bw)*dB-mB+(aw+bw)*dC+mC
        cost_c=(mA*dA+mB*dB+mC*dC)/c
        tp=I(0,q34.b)                         # slope of t lies in [0,3/4]
        ta=q34 if ob else -tp                 # obtuse: a>=2sqrt2 and t(a)<1/2 there, slope exactly 3/4
        FA=arA-cost_A/PK+ta*aA; Fw=arw-cost_w/PK+ta*aw; Fc=2*ar/c-cost_c/PK+ta*a/c
        # b,c stay below 2sqrt2 here so t(b)=t(c)=0
        out.append((FA,Fw,Fc))
    ok=b.b<(2*S2).a and a.b<(2*S2).a+0.6
    (fa,fw,fc),(ga,gw,gc)=out
    return ok and fa.b<0 and fw.a>0 and fc.a>0 and ga.a>0 and gw.a>0 and gc.a>0
def corner(k0,k1):
    """Exact value of F at the half-square (area 2, cost 2/3) when K = k0+k1*sqrt3 (rationals): F>=0 iff (2-sqrt3)*K >= 2/3.
    (2-sqrt3)(k0+k1 sqrt3) = (2k0-3k1) + (2k1-k0) sqrt3, compared with 2/3 in exact arithmetic."""
    p,q=2*k0-3*k1-Fraction(2,3),2*k1-k0
    if q==0: return p>=0
    if p>=0 and q>0: return True
    if p<=0 and q<0: return False
    return (3*q*q>=p*p) if q>0 else (p*p>=3*q*q)
DA=iv.mpf(1)/16; DW=iv.mpf(1)/32; DC=iv.mpf(1)/16
def in_nbhd(A,w,c): return (ab(A-PI/2)).b<=DA.a and w.b<=DW.a and (c-2).b<=DC.a
def F(u,s,r):
    A,B,C,sA,sB,sC,c=geom(u,s,r); b=c*sB/sC; a=c*sA/sC
    a=I(max(a.a,mpf(2)),min(a.b,mpf(4))); b=I(max(b.a,mpf(2)),min(b.b,mpf(4)))
    ar=c*c*sA*sB/sC/2
    cost=((b+c-a)*dist(A)+(a+c-b)*dist(B)+(a+b-c)*dist(C))/PK
    base=ar-S3-cost-t(b)-t(c); lo=None; H=PI/2
    if A.a<=H.b: lo=(base-t(a)).a
    if A.b>=H.a: v=(base+t(a)).a; lo=v if lo is None else min(lo,v)
    return lo
def work(bx):
    st=[(bx,0)]; n=0; mx=0; kinds=[0,0,0]
    while st:
        (u0,u1,s0,s1,r0,r1),d=st.pop(); n+=1; mx=max(mx,d)
        u=I(P6.a*0+0,0)+I(u0,u1)*P6; s=I(s0,s1); r=I(r0,r1)
        if F(u,s,r)>0: kinds[0]+=1; continue
        if u1<=mpf(1)/8 and near0(u,s,r): kinds[1]+=1; continue
        A,B,C,_,_,_,c=geom(u,s,r); w=u*s*3/4
        if in_nbhd(A,w,c): kinds[2]+=1; continue
        if d>40: return (False,n,mx,kinds,[float(x) for x in (u0,u1,s0,s1,r0,r1)])
        L=[(u1-u0)*2,(s1-s0)*(u1+mpf(1)/8),(r1-r0)*1.5]; k=L.index(max(L)); v=[u0,u1,s0,s1,r0,r1]; m=(v[2*k]+v[2*k+1])/2
        x=list(v); x[2*k+1]=m; y=list(v); y[2*k]=m; st+=[(tuple(x),d+1),(tuple(y),d+1)]
    return (True,n,mx,kinds,None)
if __name__=="__main__":
    t0=time.time()
    # neighbourhood of the half-square, split into pieces
    c0=corner(Fraction(4,3),Fraction(2,3)); print("exact value at the half-square is >= 0:",c0)
    ok=c0; M=4
    for i in range(-M,M):
        for j in range(2):
            for k in range(2):
                ok&=bool(nearR(PI/2+DA*I(i,i+1)/M, DW*I(j,j+1)/2, 2+DC*I(k,k+1)/2))
    print("half-square neighbourhood:",ok)
    m=mpf(1); g=[m*i/8 for i in range(9)]; h=[m*i/4 for i in range(5)]
    boxes=[(g[i],g[i+1],h[j],h[j+1],h[k],h[k+1]) for i in range(8) for j in range(4) for k in range(4)]
    with Pool(7) as p: res=p.map(work,boxes,chunksize=1)
    bad=[x for x in res if not x[0]]
    print("all boxes proved:",not bad,"| boxes",sum(x[1] for x in res),"| depth",max(x[2] for x in res),"| by value/near equilateral/near half-square",[sum(x[3][i] for x in res) for i in range(3)])
    for x in bad[:5]: print("undecided",x)
    print("seconds",round(time.time()-t0,1))
    if not (ok and not bad): sys.exit("NOT PROVED")
    print("interior lemma proved")
