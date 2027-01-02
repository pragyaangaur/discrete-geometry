/* The tree criterion of Theorem 1 of Paper 008, tested directly on one polycube.
 *
 * This file knows only the lower corners of the cells. It computes no volume.
 * The test follows the definitions in the paper:
 *   1. the adjacency graph is a tree;
 *   2. the numbers of edges of each colour (axis) differ by at most one, zeros included;
 *   3. P_i, the smallest subtree containing all edges of colour i, is a path;
 *   4. all steps of colour i have the same sign when P_i is walked from end to end;
 *   5. the digraph with i -> j when P_i contains an edge of colour j has no directed cycle.
 *
 * BREAK is for the self-test only. A nonzero value damages one condition on purpose.
 */
#ifndef BREAK
#define BREAK 0     /* 1: skip 2.  2: skip 3.  3: skip 4.  4: skip 5.
                       5: in 5, notice only cycles of length 2.  6: only lengths 2 and 3.
                       7: too strict, allow no arrows at all. */
#endif

int tree_criterion(int n, int d, int cell[][4])
{
    int end[16][2], axis[16], sign[16], count[4] = {0}, arrow[4] = {0};
    int edges = 0, low, high, i, j, a, e, length;
    int reach[4];

    for (i = 0; i < n; i++)
        for (j = 0; j < i; j++) {
            int distance = 0, which = 0, step = 0;
            for (a = 0; a < d && distance < 2; a++) {
                int t = cell[i][a] - cell[j][a];
                if (t) { distance += t < 0 ? -t : t; which = a; step = t; }
            }
            if (distance != 1) continue;
            if (edges == n - 1) return 0;       /* connected with n edges: not a tree */
            end[edges][0] = j; end[edges][1] = i;
            axis[edges] = which; sign[edges++] = step;
            count[which]++;
        }
    if (edges != n - 1) return 0;               /* cannot happen for a connected shape */

    low = high = count[0];
    for (a = 1; a < d; a++) {
        if (count[a] < low) low = count[a];
        if (count[a] > high) high = count[a];
    }
    if (high - low > 1 && BREAK != 1) return 0;

    for (a = 0; a < d; a++) {
        int kept[16], degree[16] = {0}, changed = 1, path = 1, at = -1, last = -1, first = 0;
        if (!count[a]) continue;
        for (e = 0; e < edges; e++) {
            kept[e] = 1;
            degree[end[e][0]]++; degree[end[e][1]]++;
        }
        while (changed)                         /* cut off end edges of other colours */
            for (changed = 0, e = 0; e < edges; e++)
                if (kept[e] && axis[e] != a && (degree[end[e][0]] == 1 || degree[end[e][1]] == 1)) {
                    kept[e] = 0; changed = 1;
                    degree[end[e][0]]--; degree[end[e][1]]--;
                }
        for (e = 0; e < edges; e++)
            if (kept[e] && axis[e] != a) arrow[a] |= 1 << axis[e];
        for (i = 0; i < n; i++) {
            if (degree[i] > 2) path = 0;
            if (degree[i] == 1) at = i;
        }
        if (!path) {
            if (BREAK == 2) continue;
            return 0;
        }
        for (;;) {                              /* walk P_a from one end to the other */
            int forward, step;
            for (e = 0; e < edges; e++)
                if (kept[e] && e != last && (end[e][0] == at || end[e][1] == at)) break;
            if (e == edges) break;
            forward = end[e][0] == at;
            at = end[e][forward];
            last = e;
            if (axis[e] != a) continue;
            step = forward ? sign[e] : -sign[e];
            if (!first) first = step;
            if (step != first && BREAK != 3) return 0;
        }
    }

    if (BREAK == 7) for (a = 0; a < d; a++) if (arrow[a]) return 0;
    if (BREAK == 4) return 1;
    for (a = 0; a < d; a++) reach[a] = arrow[a];
    for (length = 2; length <= d; length++) {   /* reach[a]: ends of walks of this length */
        int next[4];
        if (BREAK == 5 && length > 2) break;
        if (BREAK == 6 && length > 3) break;
        for (a = 0; a < d; a++) {
            next[a] = 0;
            for (j = 0; j < d; j++) if (reach[a] >> j & 1) next[a] |= arrow[j];
            if (next[a] >> a & 1) return 0;
        }
        for (a = 0; a < d; a++) reach[a] = next[a];
    }
    return 1;
}
