// Interval check of the inequality at the heart of HIGHDIM.md:  P1, P2, XA, XB <= 1.93 for all rho, c in [0,1].
// Every number is an interval [a,b]; each operation is widened outwards, so rounding is covered.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct { double a, b; } I;
static inline double dn(double x) { return x-fabs(x)*4e-16-1e-300; }
static inline double up(double x) { return x+fabs(x)*4e-16+1e-300; }
static inline I iv(double a, double b) { I r = {a, b}; return r; }
static inline I k(double x) { return iv(dn(x), up(x)); }
static inline I add(I x, I y) { return iv(dn(x.a+y.a), up(x.b+y.b)); }
static inline I sub(I x, I y) { return iv(dn(x.a-y.b), up(x.b-y.a)); }
static inline I mul(I x, I y) { double p = x.a*y.a, q = x.a*y.b, r = x.b*y.a, s = x.b*y.b; return iv(dn(fmin(fmin(p, q), fmin(r, s))), up(fmax(fmax(p, q), fmax(r, s)))); }
static inline I dvd(I x, I y) { if (y.a <= 0) { puts("division by an interval containing 0"); exit(2); } return mul(x, iv(dn(1/y.b), up(1/y.a))); }
static inline I sq(I x) { double l = fabs(x.a), h = fabs(x.b), m = fmin(l, h), M = fmax(l, h); return iv(x.a <= 0 && x.b >= 0 ? 0 : dn(m*m), up(M*M)); }
static inline I rt(I x) { return iv(dn(sqrt(fmax(x.a, 0))), up(sqrt(x.b))); }
// sine and cosine on [0, pi/2 + tiny]; library error (well under 4 units in the last place) is covered by the widening
static inline I sn(I x) { return iv(fmax(0, dn(dn(sin(x.a)))), fmin(1, up(up(sin(fmin(x.b, M_PI/2)))))); }
static inline I cs(I x) { return iv(fmax(0, dn(dn(cos(fmin(x.b, M_PI/2))))), fmin(1, up(up(cos(x.a))))); }
static inline double snc(double x) { return x < 1e-4 ? 1-x*x/6 : sin(x)/x; }                  // sin(x)/x, decreasing
static inline I sinc(I x) { return iv(snc(x.b)-1e-12, fmin(1, snc(x.a)+1e-12)); }
#define NT 5000
#define NU 9000
static const double S0 = .3, DEL = 5e-5, TARGET = 1.93; static double tt[NT+1], uu[NU+1]; static long cells = 0; static double top[4];
static int box(I rho, I c) {                             // upper bounds for the four integrals over this box of (rho, c)
  I one = k(1), pi = k(M_PI), r2 = sq(rho), m2 = sub(one, r2), s1 = k(1-S0), sum[4] = {{0, 0}, {0, 0}, {0, 0}, {0, 0}}; if (m2.a < 0) m2.a = 0;
  for (int half = 0; half < 2; half++) for (int j = 0; j < (half ? NU : NT); j++) {
    I x = half ? iv(uu[j], uu[j+1]) : iv(tt[j], tt[j+1]), w = k(x.b-x.a), t = half ? sub(one, x) : x, x2 = sq(x), an = mul(pi, x2), sm = sn(an), bg = cs(an);
    // om = pi phi/2.  First half: sin om = sin(pi t^2).  Second half: cos om = sin(pi u^2), u = 1-t.
    I C = half ? sm : bg, S = half ? bg : sm, q = half ? mul(k(2), x2) : sub(one, mul(k(2), x2)), dph = mul(k(4), x), dom = mul(mul(k(2), pi), x);
    I q2 = sq(q), L2 = add(mul(q2, m2), r2), N2 = add(add(sq(C), mul(r2, sq(S))), mul(mul(k(2), mul(rho, c)), mul(S, C)));
    L2.a = fmax(L2.a, q2.a); L2.b = fmin(L2.b, 1);              // L2 lies between q^2 and 1
    I qd = mul(q, dph), P1 = dvd(mul(sq(add(one, rho)), sq(qd)), L2), P2 = dvd(mul(mul(mul(rho, add(one, c)), k(.5)), mul(L2, sq(dom))), sq(N2));
    I dL = dvd(mul(m2, qd), L2), dN = dvd(mul(sub(mul(mul(rho, c), sub(sq(C), sq(S))), mul(m2, mul(S, C))), dom), N2), D = sub(iv(-dL.b, -dL.a), dN), E2 = rt(dvd(L2, N2));
    I ratio = dvd(mul(k(2), rt(pi)), rt(sinc(an)));             // om' / sqrt(sin(pi x^2))
    sum[0] = add(sum[0], mul(w, P1)); sum[1] = add(sum[1], mul(w, P2));
    if (t.b > S0) { I g = half ? mul(S, ratio) : dvd(mul(S, dom), rt(C)), v = sub(t, k(S0)); if (v.a < 0) v.a = 0; sum[2] = add(sum[2], mul(w, mul(E2, sq(sub(rt(C), mul(mul(v, k(.5)), sub(mul(rt(C), D), g))))))); }
    if (t.a < 1-S0) { I g = half ? dvd(mul(C, dom), rt(S)) : mul(C, ratio), v = sub(s1, t); if (v.a < 0) v.a = 0; sum[3] = add(sum[3], mul(w, mul(E2, sq(add(rt(S), mul(mul(v, k(.5)), add(mul(rt(S), D), g))))))); }
  }
  // the last piece 1-DEL < t < 1, by hand (see HIGHDIM.md): integrands at most 64 DEL^2, 10.1, 60
  double e[4] = {up(sum[0].b+64*DEL*DEL*DEL), up(sum[1].b+10.1*DEL), up(up(sum[2].b+60*DEL)/dn(s1.a*s1.a)), up(sum[3].b/dn(s1.a*s1.a))}; int ok = 1;
  for (int i = 0; i < 4; i++) if (!(e[i] <= TARGET)) ok = 0;
  if (ok) for (int i = 0; i < 4; i++) top[i] = fmax(top[i], e[i]);
  return ok;
}
static int cover(double r0, double r1, double c0, double c1, int d) {
  if (box(iv(r0, r1), iv(c0, c1))) { cells++; return 1; } if (d > 26) { printf("UNDECIDED rho %.8g..%.8g c %.6g..%.6g\n", r0, r1, c0, c1); return 0; }
  if (r0 > 0 ? log(r1/r0) >= (c1-c0) : r1 > 1e-10) { double m = r0 > 0 ? sqrt(r0*r1) : r1/8; return cover(r0, m, c0, c1, d+1) && cover(m, r1, c0, c1, d+1); }
  double m = (c0+c1)/2; return cover(r0, r1, c0, m, d+1) && cover(r0, r1, m, c1, d+1);
}
int main(int n, char **v) {
  int job = n > 1 ? atoi(v[1]) : 0, jobs = n > 2 ? atoi(v[2]) : 1, ok = 1; for (int i = 0; i <= NT; i++) tt[i] = .5*i/NT; for (int i = 0; i <= NU; i++) uu[i] = i == NU ? .5 : DEL*pow(.5/DEL, (double)i/NU); uu[0] = DEL;
  double r[42]; r[0] = 0; for (int i = 1; i <= 40; i++) r[i] = i == 40 ? 1 : pow(10, -9+9.0*(i-1)/39);
  for (int i = 0; i < 40 && ok; i++) for (int j = 0; j < 6; j++) if ((i*6+j) % jobs == job) ok &= cover(r[i], r[i+1], j/6., j == 5 ? 1 : (j+1)/6., 0);
  printf("job %d/%d: %s, %ld boxes, proved upper bounds P1 %.4f P2 %.4f XA %.4f XB %.4f\n", job, jobs, ok ? "PROVED" : "NOT PROVED", cells, top[0], top[1], top[2], top[3]); return !ok;
}
