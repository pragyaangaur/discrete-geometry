/*
 * hexes.c: exhaustive enumeration of fixed polyhexes with exact hull areas.
 *
 * A cell is the hexagon (Voronoi cell of the triangular lattice) centred at
 * a u1 + b u2 in axial coordinates. All coordinates are multiplied by 3, so
 * the six vertices of a cell are 3(a,b) + (1,1), (-1,2), (-2,1), (-1,-1),
 * (1,-2), (2,-1) in the basis u1, u2. One cell has scaled lattice area 9,
 * so 6 * (hull area in cells) = (twice the scaled lattice area) / 3.
 *
 * Usage: hexes N
 * Prints, for each n <= N, the number of fixed polyhexes, the minimum and
 * maximum of 6 * hull area, and every value of 6 * (hull area) that occurs.
 * Build: cc -O2 -o hexes hexes.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define W 48
static int N;
static int px[MAXN], py[MAXN];
static unsigned char occ[W*W];
static long long cnt[MAXN+1], best[MAXN+1], nbest[MAXN+1], worst[MAXN+1];
static unsigned char seen6[MAXN+1][4096];

static long long hull2(int k, const int *x, const int *y) {
    /* corners of all cells; at most 4k points */
    static const int OX[6] = {1,-1,-2,-1,1,2}, OY[6] = {1,2,1,-1,-2,-1};
    int u[6*MAXN], v[6*MAXN], m = 0;
    for (int i = 0; i < k; i++) for (int t = 0; t < 6; t++) { u[m] = 3*x[i]+OX[t]; v[m] = 3*y[i]+OY[t]; m++; }
    int idx[6*MAXN];
    for (int i = 0; i < m; i++) idx[i] = i;
    for (int i = 1; i < m; i++) { int t = idx[i], j = i-1;
        while (j >= 0 && (u[idx[j]] > u[t] || (u[idx[j]] == u[t] && v[idx[j]] > v[t]))) { idx[j+1] = idx[j]; j--; }
        idx[j+1] = t; }
    int h[12*MAXN+2], s = 0;
    for (int ii = 0; ii < m; ii++) { int i = idx[ii];
        while (s >= 2) { int a = h[s-2], b = h[s-1];
            long long cr = (long long)(u[b]-u[a])*(v[i]-v[a]) - (long long)(v[b]-v[a])*(u[i]-u[a]);
            if (cr <= 0) s--; else break; }
        h[s++] = i; }
    int lo = s + 1;
    for (int ii = m-2; ii >= 0; ii--) { int i = idx[ii];
        while (s >= lo) { int a = h[s-2], b = h[s-1];
            long long cr = (long long)(u[b]-u[a])*(v[i]-v[a]) - (long long)(v[b]-v[a])*(u[i]-u[a]);
            if (cr <= 0) s--; else break; }
        h[s++] = i; }
    s--;
    long long A = 0;
    for (int i = 0; i < s; i++) { int a = h[i], b = h[(i+1)%s]; A += (long long)u[a]*v[b] - (long long)u[b]*v[a]; }
    return A < 0 ? -A : A;
}

static const int DX[6] = {1,-1,0,0,1,-1}, DY[6] = {0,0,1,-1,-1,1};
static const int O = W/2;
static int allowed(int x, int y) { return y > O || (y == O && x >= O); }

static void rec(int *untried, int nu, int n) {
    while (nu > 0) {
        int c = untried[--nu];
        int x = c % W, y = c / W;
        px[n] = x; py[n] = y; occ[c] |= 1;
        int n1 = n + 1;
        cnt[n1]++;
        long long a2 = hull2(n1, px, py);
        long long a = a2 / 3;             /* 6 * area in cells */
        if (a2 % 3) { fprintf(stderr, "non-integral\n"); exit(1); }
        if (a < 4096) seen6[n1][a] = 1;
        if (worst[n1] == 0 || a < worst[n1]) worst[n1] = a;
        if (a > best[n1]) { best[n1] = a; nbest[n1] = 0; }
        if (a == best[n1]) nbest[n1]++;
        if (n1 < N) {
            int u2[6*MAXN+8]; memcpy(u2, untried, sizeof(int)*nu); int nu2 = nu;
            int added[6], na = 0;
            for (int d = 0; d < 6; d++) {
                int xx = x+DX[d], yy = y+DY[d], cc = yy*W + xx;
                if (!allowed(xx, yy) || occ[cc]) continue;
                occ[cc] |= 2; added[na++] = cc; u2[nu2++] = cc;
            }
            rec(u2, nu2, n1);
            for (int i = 0; i < na; i++) occ[added[i]] &= ~2;
        }
        occ[c] &= ~1;
    }
}

int main(int argc, char **argv) {
    N = atoi(argv[1]);
    int s = O*W + O; occ[s] = 2; int u[1] = {s};
    rec(u, 1, 0);
    for (int n = 1; n <= N; n++)
    { printf("n=%d fixed=%lld 6min=%lld 6max=%lld values:", n, cnt[n], worst[n], best[n]);
      for (int a = 0; a < 4096; a++) if (seen6[n][a]) printf(" %d", a);
      printf("\n"); }
    return 0;
}
