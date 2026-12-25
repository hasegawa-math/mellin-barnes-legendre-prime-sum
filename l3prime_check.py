# Numerical checks for version 2 (closed-form Mellin transform, no cutoff).
# Needs numpy and mpmath. Usage: python3 l3prime_check.py   (about 2 minutes; writes Pgrid_c15.npy)
import numpy as np, math, os, time
import mpmath as mp
c=1.5; KAP0=0.05
# ---- prime zeta P(c+i tau), tau=0..60, step 0.05 ----
def mob(m):
    r=1;p=2;x=m
    while p*p<=x:
        if x%p==0:
            x//=p
            if x%p==0: return 0
            r=-r
        p+=1
    if x>1: r=-r
    return r
def make_P(path="Pgrid_c15.npy"):
    if os.path.exists(path): return np.load(path)
    mp.mp.dps=22; MU=[(m,mob(m)) for m in range(1,48) if mob(m)!=0]
    taus=np.arange(0,60+1e-9,KAP0); out=np.zeros(len(taus),complex)
    for i,tau in enumerate(taus):
        s=mp.mpc(c,float(tau)); out[i]=complex(mp.fsum(mp.mpf(mu)/m*mp.log(mp.zeta(m*s)) for m,mu in MU))
    np.save(path,out); return out
PG=make_P()
ROOT={}
def roots(n):
    if n not in ROOT:
        x,_=np.polynomial.legendre.leggauss(n); ROOT[n]=(1+x)/(1-x)
    return ROOT[n]
# ---- size of sum a_j^{s/2} relative to n^c ----
print("(2a) |sum_j a_j^{s/2}|/n^c at tau=0,5,10,20,40")
for n in (10,30,100,300,1000,3000):
    la=np.log(roots(n)); print(n," ".join(f"{abs(np.exp((c+1j*t)/2*la).sum())/n**c:.4f}" for t in (0,5,10,20,40)))
# ---- the whole procedure without the zeros a_j ----
def far(n,w):
    s=0.0; T=1.0; j=0
    while True:
        j+=1; T*=((n-j+1)/j)**2*w; s+=T
        if T<1e-19*s or j>=n: return math.log1p(s), j
def lap(n,t,L):
    kap=2*t/(t+1)**2
    N=int(math.ceil(math.sqrt(2.2*n*kap*L)))+int(math.ceil(2*L)); kmax=N//2
    if n*kap>L and (L+5)/(n*kap)<2:
        kmax=min(kmax,int(math.ceil(N/(2*math.pi)*math.acos(max(-1.0,1-(L+5)/(n*kap)*1.0001))))+1)
    k=np.arange(0,kmax+1); x=-kap*(1-np.cos(2*math.pi*k/N))
    e=np.where(x>-1,np.exp(n*np.log1p(np.maximum(x,-1+1e-300))),0.0)
    wts=np.full(kmax+1,2.0); wts[0]=1.0
    if kmax==N//2 and N%2==0: wts[-1]=1.0
    return 2*n*math.log1p(1/t)+math.log((wts*e).sum()/N), kmax+1
def g(n,u,L,cnt):
    w=math.exp(-2*u)
    if n*n*w<0.25: v,j=far(n,w); cnt[1]+=j; return v
    if n*n/w<0.25: v,j=far(n,1/w); cnt[1]+=j; return v-2*n*u
    v,k=lap(n,math.exp(u),L); cnt[0]+=k; return v
def pipeline(n,eps):
    A=math.log(n**c/eps)+3
    T=min(60.0,2/math.pi*A); step=max(1,int((2*math.pi*0.4/(A+0.4*math.log(n)))/KAP0)); kap=step*KAP0
    idx=np.arange(0,int(T/KAP0)+1,step); taus=idx*KAP0; P=PG[idx]; h=math.pi/taus[-1]
    U2=(math.log(n*n/eps)+math.log(T)+3)/(2-c); U1=(math.log(2*n/eps)+math.log(T)+2*math.log(A)+3)/c
    u=np.arange(-int(U1/h)-1,int(U2/h)+2)*h; cnt=[0,0]
    wu=np.array([g(n,x,A,cnt) for x in u])*np.exp(c*u)*h
    I=np.array([np.sum(wu*np.exp(1j*t*u)) for t in taus]); f=(I*P).real
    return (f.sum()-0.5*f[0])*kap/math.pi, dict(Ntau=len(taus),T=float(taus[-1]),kap=kap,Nu=len(u),lap_nodes=cnt[0],far_terms=cnt[1])
def ref(n):
    la=np.log(roots(n)); s=c+1j*np.arange(1201)*KAP0
    G=np.array([np.pi/(z*np.sin(np.pi*z/2))*np.exp(z/2*la).sum() for z in s]); f=(G*PG).real
    return (f.sum()-0.5*f[0])*KAP0/math.pi
print("(2b) Laplace trapezoid vs root product")
for n in (19,199,3000):
    a=roots(n)
    for L in (15,25):
        print(n,L,max(abs(math.expm1(lap(n,t,L)[0]-np.log1p(a/t**2).sum())) for t in (1e-3,0.05,0.3,0.7,0.95,1.0,1.05,1.5,3,20,1e3)))
print("(2c) full pipeline")
for n in (19,49,199,1000,3000,10**4,10**5,10**6):
    R=ref(n) if n<=3000 else float('nan')
    for eps in (1e-6,1e-9):
        S,info=pipeline(n,eps); print(f"n={n} eps={eps:g}: S={S:.10f} ref={R:.10f} diff={S-R:+.1e} {info}")
