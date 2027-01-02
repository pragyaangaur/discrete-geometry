/* For every polycube with N cells, D = 3 or 4: exact hull volume and tree criterion.
 *
 * The listing (Redelmeier's algorithm) and the integer volume routines nvol and volume
 * are those of ../independent-counts/enumerate.c, included unchanged. The criterion is in
 * criterion.c. Nothing here decides which volume is the maximum: the output is a table
 *     volume  criterion(0/1)  number of shapes  one example
 * and run.py compares the two answers once the largest volume of all parts is known.
 *
 * Speed: many shapes differ only in their last cell. The facets of the hull of the other
 * N-1 cells are found once; adding a point x then adds one cone for every facet x is
 * outside of. With -DDIRECT each volume is also computed by volume() from scratch and the
 * program stops if the two differ.
 *
 * Usage: classify N [part parts]. First output line: shapes, then the stabiliser sum of
 * the shapes of largest volume in this part (used only to compare with counts.txt).
 */
#define main enumerate_main
#include "../independent-counts/enumerate.c"
#undef main

int tree_criterion(int n, int d, int cell[][4]);

#define VOLUMES 20000
static long long table[VOLUMES][2];
static int example[VOLUMES][2][MAXN][K];

struct facet { int normal[K], level, side, area, divisor; };
struct base {                   /* hull of the first N-1 cells projected to the axes in set */
    int k, m, p[MAXN][K], volume, nf;
    struct facet f[512];
};
static struct base base[1 << D];

static int minor3(int e[3][K], int x, int y, int z)
{
    return e[0][x] * (e[1][y] * e[2][z] - e[1][z] * e[2][y])
         - e[0][y] * (e[1][x] * e[2][z] - e[1][z] * e[2][x])
         + e[0][z] * (e[1][x] * e[2][y] - e[1][y] * e[2][x]);
}

static int dot(int k, const int *u, const int *v)
{
    int a, s = 0;
    for (a = 0; a < k; a++) s += u[a] * v[a];
    return s;
}

/* all facets of a full-dimensional hull, k >= 2: try the plane through every k points */
static void find_facets(struct base *b)
{
    int k = b->k, n = b->m, idx[K], masks[512], a, i, m;
    b->nf = 0;
    for (a = 0; a < k; a++) idx[a] = a;
    for (;;) {
        int e[K - 1][K], nm[K], level, above = 0, below = 0, face = 0, axis;
        for (i = 1; i < k; i++)
            for (a = 0; a < k; a++) e[i - 1][a] = b->p[idx[i]][a] - b->p[idx[0]][a];
        if (k == 2) {
            nm[0] = e[0][1]; nm[1] = -e[0][0];
        } else if (k == 3) {
            nm[0] = e[0][1] * e[1][2] - e[0][2] * e[1][1];
            nm[1] = e[0][2] * e[1][0] - e[0][0] * e[1][2];
            nm[2] = e[0][0] * e[1][1] - e[0][1] * e[1][0];
        } else {
            nm[0] = minor3(e, 1, 2, 3); nm[1] = -minor3(e, 0, 2, 3);
            nm[2] = minor3(e, 0, 1, 3); nm[3] = -minor3(e, 0, 1, 2);
        }
        for (axis = 0; axis < k && !nm[axis]; axis++) ;
        if (axis < k) {
            level = dot(k, nm, b->p[idx[0]]);
            for (m = 0; m < n && !(above && below); m++) {
                int s = dot(k, nm, b->p[m]) - level;
                if (s > 0) above = 1; else if (s < 0) below = 1; else face |= 1 << m;
            }
            if (!(above && below)) {
                for (i = 0; i < b->nf && masks[i] != face; i++) ;
                if (i == b->nf) {
                    struct facet *f = &b->f[b->nf];
                    int q[MAXN][K], c = 0, t;
                    if (b->nf == 512) { fprintf(stderr, "too many facets\n"); exit(1); }
                    masks[b->nf++] = face;
                    for (m = 0; m < n; m++)
                        if (face >> m & 1) {
                            for (a = 0, t = 0; a < k; a++) if (a != axis) q[c][t++] = b->p[m][a];
                            c++;
                        }
                    memcpy(f->normal, nm, sizeof nm);
                    f->level = level;
                    f->side = above ? -1 : 1;           /* outward direction */
                    f->area = nvol(k - 1, c, q);
                    f->divisor = abs(nm[axis]);
                }
            }
        }
        for (i = k - 1; i >= 0 && idx[i] == n - k + i; i--) ;
        if (i < 0) break;
        for (idx[i]++, i++; i < k; i++) idx[i] = idx[i - 1] + 1;
    }
}

static void prepare(int n)      /* n cells are fixed; one more will be added */
{
    int set, i, j, a;
    for (set = 1; set < 1 << D; set++) {
        struct base *b = &base[set];
        b->m = 0;
        for (i = 0; i < n; i++) {
            for (a = 0, b->k = 0; a < D; a++) if (set >> a & 1) b->p[b->m][b->k++] = cell[i][a];
            for (j = 0; j < b->m; j++) if (!memcmp(b->p[j], b->p[b->m], b->k * sizeof(int))) break;
            if (j == b->m) b->m++;
        }
        b->volume = nvol(b->k, b->m, b->p);
        if (b->k > 1 && b->volume) find_facets(b);
    }
}

static int volume_with(const int *c)    /* D! times the volume after adding the cell c */
{
    static const int factorial[5] = {1, 1, 2, 6, 24};
    int total = FACT, set, i, a, k;
    for (set = 1; set < 1 << D; set++) {
        struct base *b = &base[set];
        int *x = b->p[b->m], v = b->volume;
        for (a = 0, k = 0; a < D; a++) if (set >> a & 1) x[k++] = c[a];
        if (k == 1 || !v) {
            v = nvol(k, b->m + 1, b->p);        /* a repeated point does no harm here */
        } else {
            for (i = 0; i < b->nf; i++) {
                const struct facet *f = &b->f[i];
                int h = f->side * (dot(k, f->normal, x) - f->level);
                if (h > 0) {
                    h *= f->area;
                    if (h % f->divisor) { fprintf(stderr, "inexact\n"); exit(1); }
                    v += h / f->divisor;
                }
            }
        }
        total += FACT / factorial[k] * v;
    }
    return total;
}

static void record(int v)
{
    int yes = tree_criterion(target, D, cell);
    if (v < 0 || v >= VOLUMES) { fprintf(stderr, "volume out of range\n"); exit(1); }
#ifdef DIRECT
    if (v != volume(target)) { fprintf(stderr, "volume routines differ\n"); exit(1); }
#endif
    if (!table[v][yes]++) memcpy(example[v][yes], cell, sizeof cell);
    fixed_count++;
    if (v > best) { best = v; stab_sum = 0; }
    if (v == best) stab_sum += stabiliser(target);
}

static void walk(const int *untried, int count, int size)      /* as grow() in enumerate.c */
{
    static const int step[8] = {1, -1, SIDE, -SIDE, SIDE * SIDE, -SIDE * SIDE,
                                SIDE * SIDE * SIDE, -SIDE * SIDE * SIDE};
    int list[2 * D * MAXN], ready = 0;
    memcpy(list, untried, count * sizeof(int));
    while (count) {
        int at = list[--count], added[2 * D], na = 0, i, a, v = at;
        for (a = 0; a < D; a++, v /= SIDE) cell[size][a] = v % SIDE - 12;
        if (size + 1 == SPLIT && target > SPLIT && prefix_count++ % parts != part) continue;
        if (size + 1 == target) {
            if (!ready && size) { prepare(size); ready = 1; }
            record(size ? volume_with(cell[size]) : volume(1));
            continue;
        }
        for (i = 0; i < 2 * D; i++) {
            int nb = at + step[i];
            if (nb > ORIGIN && !seen[nb]) {
                seen[nb] = 1;
                added[na] = nb;
                list[count + na++] = nb;
            }
        }
        walk(list, count + na, size + 1);
        for (i = 0; i < na; i++) seen[added[i]] = 0;
    }
}

int main(int argc, char **argv)
{
    int start[1] = {ORIGIN}, v, yes, i, a;
    target = argc > 1 ? atoi(argv[1]) : 8;
    if (argc > 3) { part = atoi(argv[2]); parts = atoi(argv[3]); }
    if (target < 1 || target > MAXN || parts < 1) return 2;
    if (target <= SPLIT && part) { printf("0 0\n"); return 0; }
    seen[ORIGIN] = 1;
    walk(start, 1, 0);
    printf("%.0f %.0f\n", (double)fixed_count, (double)stab_sum);   /* all < 2^53 */
    for (v = 0; v < VOLUMES; v++)
        for (yes = 0; yes < 2; yes++)
            if (table[v][yes]) {
                printf("%d %d %.0f ", v, yes, (double)table[v][yes]);
                for (i = 0; i < target; i++)
                    for (a = 0; a < D; a++)
                        printf("%d%c", example[v][yes][i][a], a < D - 1 ? ',' : i < target - 1 ? ';' : '\n');
            }
    return 0;
}
