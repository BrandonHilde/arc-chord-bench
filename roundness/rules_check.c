// Checks the path rules in rules.txt for ALMOST.md: for every rule, a proved bound for arc / chord over all pairs with H1 <= chord^2 <= H2. The letters are those of ALMOST.md.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define T 32768                       // time steps
#define NK 13                         // knots of A at 0, 1/12, ..., 1; Y, G, C are symmetric in time and have knots 1..6 given
static double Y[T+1], A[T+1], G[T+1], C[T+1], xs[T+2], ys[T+2];
static double at(const double *k, int i) { double x = (double)i/T*(NK-1); int j = (int)x; if (j > NK-2) j = NK-2; return k[j]+(k[j+1]-k[j])*(x-j); }
// least-energy curve from p to q above sqrt(share)+ at the time steps: the upper hull. Returns the energy
static double hull(double p, double q, const double *s) {
  int n = 1; xs[0] = 0; ys[0] = p;
  for (int i = 1; i <= T; i++) { if (i < T && s[i] <= 0) continue; double x = (double)i/T, y = i == T ? q : sqrt(s[i]); while (n > 1 && (ys[n-1]-ys[n-2])*(x-xs[n-2]) <= (y-ys[n-2])*(xs[n-1]-xs[n-2])) n--; xs[n] = x; ys[n++] = y; }
  double e = 0; for (int j = 1; j < n; j++) e += (ys[j]-ys[j-1])*(ys[j]-ys[j-1])/(xs[j]-xs[j-1]);
  return e;
}
static double share[T+1];
static void falling(double b) { for (int i = 0; i <= T; i++) share[i] = A[i]-C[i]*(1+b)*(1+b); }                                  // coordinate from 1 to -b
static void both_up(double v) { for (int i = 0; i <= T; i++) share[i] = A[i]+A[T-i]*v*v+G[i]*v-C[i]*(1-v)*(1-v); }              // coordinate from 1 to v
int main(int n, char **v) {
  FILE *f = fopen(n > 1 ? v[1] : "rules.txt", "r"); double H1, H2, c, z[29], last = 2.1, worst = 0; int ok = 1, rules = 0; if (!f) return 1;
  while (fscanf(f, "%lf %lf %lf", &H1, &H2, &c) == 3) {
    if (!(H1 > 0 && H1 < H2 && H2 < 1e3 && c >= 1 && c < 10)) { puts("NOT PROVED: bad input"); return 1; }
    for (int i = 0; i < 29; i++) if (fscanf(f, "%lf", z+i) != 1 || !isfinite(z[i])) { puts("NOT PROVED: bad input"); return 1; }
    double ky[NK] = {0}, ka[NK] = {1}, kg[NK] = {0}, kc[NK] = {0}; for (int i = 1; i < 7; i++) { ky[i] = ky[12-i] = z[i-1]; kg[i] = kg[12-i] = z[16+i]; kc[i] = kc[12-i] = z[22+i]; } for (int i = 1; i < 12; i++) ka[i] = z[5+i];
    double EY = 0, dY = 0, cross = 0, Gm = 0, Cm = 0, dC = 0; int good = H1 <= last && c >= 1 && H2 <= 136.0001;
    for (int i = 0; i <= T; i++) { Y[i] = at(ky, i); double r = 1-Y[i]*Y[i], tot = at(ka, i)+at(ka, T-i)-at(kc, i)*H2; if (Y[i] < 0 || Y[i] > 1 || (r > 0 && tot <= 0)) { good = 0; tot = 1; } double s = r > 0 ? r/tot : 0; A[i] = s*at(ka, i); C[i] = s*at(kc, i); G[i] = at(kg, i); if (A[i] < 0 || C[i] < 0 || G[i] < 0) good = 0; }
    A[0] = 1; A[T] = 0; C[0] = C[T] = G[0] = G[T] = 0;
    for (int i = 0; i <= T; i++) { if (A[i]+A[T-i]-C[i]*H2+Y[i]*Y[i] < 1-1e-12) good = 0; Gm = fmax(Gm, G[i]); Cm = fmax(Cm, C[i]); if (i == T) break;
      double y = Y[i+1]-Y[i]; EY += y*y*T; dY = fmax(dY, y*y); dC = fmax(dC, fabs(C[i+1]-C[i])); cross = fmax(cross, fabs(A[i+1]-A[i])+fabs(A[T-i]-A[T-i-1])+fabs(G[i+1]-G[i])+fabs(C[i+1]-C[i])*H2); }
    double a = 0, gap = 0, b0 = 1e6, at_a = 0;
    for (double b1 = 0; b1 < b0; ) { double b2 = fmin(b0, b1+.002*(1+b1)), d = c*(b2-b1)*(b2-b1)/4; falling(b1); for (int j = 0; j < 2; j++) { double b = j ? b2 : b1, x = hull(1, -b, share)-c*(1+b)*(1+b)+d; if (x > a) { a = x; at_a = -b; } } b1 = b2; }
    falling(b0); int k0 = 0; for (int i = 0; i <= T; i++) if (share[i] > 0) k0 = i+1; if (1/(1-(double)k0/T) > c || hull(1, -b0, share) > c*(1+b0)*(1+b0)) { good = 0; printf("  steep directions fail: floor ends at %.4f, energy/(1+b)^2 %.4f, c %.4f\n", (double)k0/T, hull(1, -b0, share)/(1+b0)/(1+b0), c); }
    int V = 2000; for (int i = 0; i < V; i++) { double v1 = (double)i/V, v2 = (double)(i+1)/V, g = (v2-v1)*(v2-v1)/4/(v1+v2); gap = fmax(gap, g); for (int j = 0; j < 2; j++) { double w = j ? v2 : v1; both_up(w); double x = (hull(1, w, share)-c*(1-w)*(1-w)+2*c*g)/(1+w*w); if (x > a) { a = x; at_a = w; } } }
    // the limit 1.2687 is the one in (R3); the text then adds an error below 0.001
    double lost = dY/4+cross+2*(Gm+2*Cm)*gap+4*dC*gap+1e-9, tau = c+(2*a+EY)/H1, r = sqrt(tau/(1-lost))+1e-9;
    printf("%7.2f <= H <= %-7.2f a %.4f (at %.3f) c %.4f  int Y'^2 %.4f  lost %.5f  arc/chord <= %.5f%s\n", H1, H2, a, at_a, c, EY, lost, r, good ? "" : "   CONDITION FAILS"); if (!good || !(r < 1.2687)) ok = 0; worst = fmax(worst, r); last = H2; rules++;
  }
  if (!feof(f) || !(last >= 136)) ok = 0;
  double h = sqrt(2.1), close = log((2+h)/(2-h))/h, far = 1+M_PI/sqrt(136); printf("chord^2 <= 2.1: %.5f    chord^2 >= 136: %.5f\n", close, far); if (close >= 1.2699 || far >= 1.2699) ok = 0; worst = fmax(worst, fmax(close, far));
  printf("%s: %d rules, largest bound %.5f\n", ok ? "ALL RULES HOLD, bound below 1.27" : "NOT PROVED", rules, worst); return !ok;
}
