// Proof by computer that the surface X(u) = exp(f(u)) u, |u| = 1,
//   f = 0.32 s + 0.12 s^2 + 0.07 (1.5 q - 0.5),   s = 3 sqrt(3) xyz,   q = x^4 + y^4 + z^4,
// has (distance along the surface) < T (straight distance) for every pair of points.  See PROOF.md for why each bound holds.
//   certify constants            checks the three constants B, LAM, RMIN used below
//   certify T job jobs           covers all pairs with first point in the job's share of the symmetry triangle
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef struct { double x, y, z; } V;
#define S33 5.196152422706632
static const double C1 = .32, C2 = .12, C3 = .07, B = 7.0, LAM = 1.80, RMIN = .81, SLOP = 1e-9;
static inline V mk(double x, double y, double z) { V v = {x, y, z}; return v; }
static inline V add(V a, V b) { return mk(a.x+b.x, a.y+b.y, a.z+b.z); }
static inline V sub(V a, V b) { return mk(a.x-b.x, a.y-b.y, a.z-b.z); }
static inline V mul(V a, double k) { return mk(a.x*k, a.y*k, a.z*k); }
static inline double dot(V a, V b) { return a.x*b.x+a.y*b.y+a.z*b.z; }
static inline double len(V a) { return sqrt(dot(a, a)); }
static inline V unit(V a) { return mul(a, 1/len(a)); }
static inline V cross(V a, V b) { return mk(a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x); }
static inline double ang(V a, V b) { return 2*asin(fmin(1, len(sub(a, b))/2)); }
static inline double f(V u) { double s = S33*u.x*u.y*u.z, q = u.x*u.x*u.x*u.x+u.y*u.y*u.y*u.y+u.z*u.z*u.z*u.z; return C1*s+C2*s*s+C3*(1.5*q-.5); }
static inline V X(V u) { return mul(u, exp(f(u))); }
static inline V grad(V u) { double s = S33*u.x*u.y*u.z, k = (C1+2*C2*s)*S33, m = 6*C3; return mk(k*u.y*u.z+m*u.x*u.x*u.x, k*u.x*u.z+m*u.y*u.y*u.y, k*u.x*u.y+m*u.z*u.z*u.z); }
static inline V normal(V u) { V g = grad(u); g = sub(g, mul(u, dot(g, u))); return unit(sub(u, g)); }
// ---- constants -------------------------------------------------------------------------------------------------------
static double bB, bL, bR;
static void cell(V a, V b, V c, int d) {
  if (d) { V p = unit(add(a, b)), q = unit(add(b, c)), r = unit(add(a, c)); cell(a, p, r, d-1); cell(p, b, q, d-1); cell(r, q, c, d-1); cell(p, q, r, d-1); return; }
  V u = unit(add(add(a, b), c)); double R = fmax(ang(u, a), fmax(ang(u, b), ang(u, c))), er = exp(f(u)); int M = 1000; double dl = R+M_PI/M/2;
  V e1 = unit(cross(u, fabs(u.x) < .8 ? mk(1, 0, 0) : mk(0, 1, 0))), e2 = cross(u, e1), g = grad(u); double s = S33*u.x*u.y*u.z, k = (C1+2*C2*s)*S33, gu = dot(g, u);
  // G1, G2, G3 bound the first three derivatives of the polynomial f; EM bounds exp f
  const double G1 = 2.1, G2 = 6.78, G3 = 18.84, EM = 1.67; double dfp = (G2+G1)*dl, dfpp = (G3+3*G2+G1)*dl;
  for (int i = 0; i < M; i++) {
    double t = M_PI*i/M; V e = add(mul(e1, cos(t)), mul(e2, sin(t))); double p = dot(g, e), sd = S33*(e.x*u.y*u.z+u.x*e.y*u.z+u.x*u.y*e.z);
    double h = k*2*(e.x*e.y*u.z+e.x*u.y*e.z+u.x*e.y*e.z)+2*C2*sd*sd+18*C3*(e.x*e.x*u.x*u.x+e.y*e.y*u.y*u.y+e.z*e.z*u.z*u.z)-gu;
    double y1 = fabs(h+p*p-1)+dfpp+(2*fabs(p)+dfp)*dfp, y2 = 2*(fabs(p)+dfp), grow = exp(G1*dl);
    bB = fmax(bB, er*grow*sqrt(y1*y1+y2*y2)); bL = fmax(bL, er*grow*sqrt(1+(fabs(p)+dfp)*(fabs(p)+dfp)));
    if (er*grow > EM) { puts("EM too small"); exit(1); }
  }
  bR = fmin(bR, er*exp(-G1*R));
}
// ---- paths: any path is allowed, so nothing here needs proof -----------------------------------------------------------
#define KM 64
static double rough(V *w, int n) { double l = 0; V a = X(w[0]); for (int i = 1; i <= n; i++) { V b = X(w[i]); l += len(sub(b, a)); a = b; } return l; }
static void arc(V a, V b, V *w, int n) { double t = ang(a, b), s = sin(t); for (int i = 0; i <= n; i++) w[i] = i == 0 ? a : i == n ? b : unit(add(mul(a, sin(t*(n-i)/n)/s), mul(b, sin(t*i/n)/s))); }
static void tighten(V *w, int n, int it) {
  V x[KM+1], nn[KM+1], vel[KM+1]; memset(vel, 0, sizeof vel); for (int i = 0; i <= n; i++) x[i] = X(w[i]);
  for (int k = 0; k < it; k++) { V old = x[0];
    for (int i = 1; i < n; i++) { if (k%8 == 0) nn[i] = normal(w[i]); V v = sub(mul(add(old, x[i+1]), .5), x[i]); v = sub(v, mul(nn[i], dot(v, nn[i]))); vel[i] = add(mul(vel[i], .8), v); old = x[i]; V y = add(x[i], mul(vel[i], .5)); w[i] = unit(y); x[i] = X(w[i]); } }
}
static int path(V p, V q, V *best, int eff) {        // eff 0: great circle only; 1, 2: also paths through other points, tightened
  double t = ang(p, q); int n = (int)ceil(t/.075); if (n < 4) n = 4; if (n%2) n++; if (n > KM) n = KM;
  V c[13][KM+1]; double l[13]; int m = 0; if (t < 3.05) { arc(p, q, c[0], n); l[0] = rough(c[0], n); m = 1; if (eff == 0) { memcpy(best, c[0], sizeof(V)*(n+1)); return n; } }
  if (t > .3) { double push = t > 1.5 ? 1.2 : .25+.6*t; V e1 = unit(cross(p, fabs(p.x) < .8 ? mk(1, 0, 0) : mk(0, 1, 0))), e2 = cross(p, e1); for (int j = 0; j < 12; j++) { double a = 2*M_PI*j/12; V w = add(mul(e1, cos(a)), mul(e2, sin(a))); w = unit(add(add(p, q), mul(w, push))); arc(p, w, c[m], n/2); arc(w, q, c[m]+n/2, n/2); l[m] = rough(c[m], n); m++; } }
  double bl = 1e9; for (int k = 0; k < (eff == 1 ? 2 : 5) && k < m; k++) { int b = 0; for (int j = 1; j < m; j++) if (l[j] < l[b]) b = j; l[b] = 1e9; tighten(c[b], n, eff == 1 ? 60 : 200); double r = rough(c[b], n); if (r < bl) { bl = r; memcpy(best, c[b], sizeof(V)*(n+1)); } }
  return n;
}
static double bounded(V a, V b) {                      // proved upper bound for the length of the great-circle arc a-b drawn on the surface
  int n = 6; V w[7]; double t = ang(a, b), h = t/n; if (t < 1e-9) return 2*LAM*t; arc(a, b, w, n); double e = B*B*h*h*h*h/12, l = 0; V x = X(a); for (int i = 1; i <= n; i++) { V y = X(w[i]), d = sub(y, x); l += sqrt(dot(d, d)+e); x = y; } return l;
}
// ---- covering ---------------------------------------------------------------------------------------------------------
static double T, worst = -9; static long leaves = 0, tried = 0, failed = 0; static int deepest = 0;
typedef struct { V v[3]; } Tri;
static double radius(Tri *t, V *c) { *c = unit(add(add(t->v[0], t->v[1]), t->v[2])); double r = 0; for (int i = 0; i < 3; i++) r = fmax(r, ang(*c, t->v[i])); return r; }
static void split(Tri *t, Tri *o) { V a = t->v[0], b = t->v[1], c = t->v[2], p = unit(add(a, b)), q = unit(add(b, c)), r = unit(add(a, c)); o[0] = (Tri){{a, p, r}}; o[1] = (Tri){{p, b, q}}; o[2] = (Tri){{r, q, c}}; o[3] = (Tri){{p, q, r}}; }
static int test(Tri *P, V p, double Rp, Tri *Q, V q, double Rq, int eff) {
  V w[KM+1], xp[3], xq[3]; int n = path(p, q, w, eff); V a = w[1], b = w[n-1], xa = X(a), xb = X(b); double mid = 0; for (int i = 1; i < n-1; i++) mid += bounded(w[i], w[i+1]);
  double wa = ang(p, a)+Rp, wb = ang(q, b)+Rq, ea = B*B*wa*wa*wa*wa/12, eb = B*B*wb*wb*wb*wb/12, Ea[3], Eb[3]; for (int i = 0; i < 3; i++) { xp[i] = X(P->v[i]); xq[i] = X(Q->v[i]); V d = sub(xp[i], xa); Ea[i] = sqrt(dot(d, d)+ea); d = sub(xq[i], xb); Eb[i] = sqrt(dot(d, d)+eb); }
  double Cm = fmax(len(sub(X(p), X(q)))-LAM*(Rp+Rq), 2*RMIN*sin(fmax(0, ang(p, q)-Rp-Rq)/2)); if (Cm <= 0) return 0;
  double K = B+T*(LAM*LAM/Cm+B), extra = K*(1/cos(Rp)-1)+K*(1/cos(Rq)-1), F = -9; if (!isfinite(mid+extra)) return 0; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) F = fmax(F, Ea[i]+mid+Eb[j]-T*len(sub(xp[i], xq[j]))); F += extra+SLOP;
  if (F < 0) { worst = fmax(worst, F); return 1; } return 0;
}
static void cover(Tri P, Tri Q, int d) {
  V p, q; double Rp = radius(&P, &p), Rq = radius(&Q, &q), far = ang(p, q)+Rp+Rq; tried++; if (d > deepest) deepest = d;
  if (far <= .4 && 1+B*B*far*far/12/pow(2*RMIN*sin(far/2)/far, 2) < T*T-SLOP) { leaves++; return; }
  if (Rp+Rq < .35) for (int e = 0; e < 3; e++) { if (e == 2 && Rp+Rq > .1) break; if (test(&P, p, Rp, &Q, q, Rq, e)) { leaves++; return; } }
  if (failed > 50) return;
  if (Rp+Rq < .004) { failed++; if (failed < 4) printf("cannot decide near (%.4f %.4f %.4f) (%.4f %.4f %.4f)\n", p.x, p.y, p.z, q.x, q.y, q.z); return; }
  Tri o[4]; if (Rp >= Rq) { split(&P, o); for (int i = 0; i < 4; i++) cover(o[i], Q, d+1); } else { split(&Q, o); for (int i = 0; i < 4; i++) cover(P, o[i], d+1); }
}
int main(int c, char **v) {
  double k = 1/sqrt(3); Tri D = {{{1, 0, 0}, {k, k, k}, {k, k, -k}}};
  if (c == 2) { bB = bL = 0; bR = 9; cell(D.v[0], D.v[1], D.v[2], 9); int ok = bB <= B && bL <= LAM && bR >= RMIN; printf("proved: |X''| <= %.4f (used %.2f), |X'| <= %.4f (used %.2f), radius >= %.4f (used %.2f): %s\n", bB, B, bL, LAM, bR, RMIN, ok ? "constants hold" : "CONSTANTS FAIL"); return !ok; }
  T = atof(v[1]); int job = atoi(v[2]), jobs = atoi(v[3]); Tri L[256]; int n = 1; L[0] = D; for (int s = 0; s < 4; s++) { Tri M[256]; for (int i = 0; i < n; i++) split(&L[i], M+4*i); n *= 4; memcpy(L, M, sizeof(Tri)*n); }
  for (int i = job; i < n; i += jobs) for (int o = 0; o < 8; o++) { Tri Q = {{{o&1 ? 1 : -1, 0, 0}, {0, o&2 ? 1 : -1, 0}, {0, 0, o&4 ? 1 : -1}}}; cover(L[i], Q, 0); }
  printf("T %.4f job %d/%d: %s, %ld patches proved, %ld tried, depth %d, undecided %ld\n", T, job, jobs, failed ? "NOT PROVED" : "PROVED", leaves, tried, deepest, failed); return failed != 0;
}
