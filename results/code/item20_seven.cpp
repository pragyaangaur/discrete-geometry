// Exact verification for seven spatial steps. Compile with C++17 and assertions.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Int = std::int64_t;
using Matrix = std::array<std::array<Int, 7>, 7>;
Mask triple[7][7][7], group[7][7][7][7], negative, positive;
int sign[7][7][7];
int planar[7][7][7], spatial[7][7], peel[7][7][7], cut[7][7];
bool rightTie;
Int nodes, pruned, words[5], matrices, small, retries;

int sizeOf(Mask m) { return __builtin_popcountll(m); }
int loss(Mask m) {
    return std::min(sizeOf(m & negative), sizeOf(m & positive));
}
int choose(int a, int b, int left, int right) {
    return left > right || (left == right && !rightTie) ? a : b;
}

// Maximize the guaranteed number of omissions over both endpoint choices.
int plane(int a, int b, int k) {
    if (b-a < 2) return 0;
    int& ans = planar[a][b][k];
    if (ans >= 0) return ans;
    int l = loss(group[a+1][b][a][k]) + plane(a+1,b,k);
    int r = loss(group[a][b-1][b][k]) + plane(a,b-1,k);
    peel[a][b][k] = choose(a,b,l,r);
    return ans = std::max(l,r);
}
int space(int a, int b) {
    if (b-a < 3) return 0;
    int& ans = spatial[a][b];
    if (ans >= 0) return ans;
    int l = plane(a+1,b,a) + space(a+1,b);
    if (l >= 5) return ans = l;  // Already enough to prune.
    int r = plane(a,b-1,b) + space(a,b-1);
    cut[a][b] = l >= r ? a : b;
    return ans = std::max(l,r);
}
int solve(bool right) {
    rightTie = right;
    for (auto& row : spatial) for (auto& e : row) e = -1;
    for (auto& slab : planar) for (auto& row : slab) for (auto& e : row) e = -1;
    return space(0,6);
}

// Newton identities for det(t I - H). Count sign changes ignoring zero.
int variations(const Matrix& h) {
    Matrix p{};
    for (int i=0; i<7; ++i) p[i][i] = 1;
    Int trace[8]{}, c[8]{1};
    int last = 1, changes = 0;
    for (int k=1; k<=7; ++k) {
        Matrix q{};
        for (int i=0; i<7; ++i)
            for (int j=0; j<7; ++j)
                for (int l=0; l<7; ++l) q[i][j] += p[i][l]*h[l][j];
        p = q;
        for (int i=0; i<7; ++i) trace[k] += p[i][i];
        for (int j=1; j<=k; ++j) c[k] -= c[k-j]*trace[j];
        assert(c[k] % k == 0);
        c[k] /= k;
        if (c[k]) {
            int next = c[k] > 0 ? 1 : -1;
            changes += next != last;
            last = next;
        }
    }
    return changes;
}

bool checkForm(Mask dropped) {
    if (sizeOf(dropped) >= 5) { ++small; return true; }
    ++matrices;
    int c[7][7][7]{};
    for (int i=0; i<7; ++i) for (int k=0; k<7; ++k) for (int l=k+1; l<7; ++l) {
        Mask m = triple[i][k][l];
        if (!(m & dropped))
            c[i][k][l] = sign[i][k][l] * ((negative & m) ? -1 : 1);
    }
    Matrix h{};
    for (int i=0; i<7; ++i) for (int j=0; j<7; ++j) {
        for (int k=0; k<7; ++k) for (int l=k+1; l<7; ++l)
            h[i][j] += c[i][k][l]*c[j][k][l];
        if (i == j) h[i][j] -= 30;
    }
    return variations(h) <= 2;
}

bool checkPlan(int score) {
    std::vector<Mask> mixed;
    int a=0, b=6, tally=0;
    Mask used=0;
    while (b-a >= 3) {
        int k = cut[a][b];
        assert(k == a || k == b);
        if (k == a) ++a; else --b;
        int i=a, j=b;
        while (j-i >= 2) {
            int z = peel[i][j][k];
            assert(z == i || z == j);
            if (z == i) ++i; else --j;
            Mask m = group[i][j][z][k];
            assert(!(used & m) && sizeOf(m) == j-i+1);
            used |= m;
            tally += loss(m);
            if (loss(m)) mixed.push_back(m);
        }
    }
    assert(tally == score && mixed.size() <= 4);
    for (unsigned v=0; v<(1u << mixed.size()); ++v) {
        Mask dropped = 0;
        for (unsigned j=0; j<mixed.size(); ++j)
            dropped |= mixed[j] & ((v >> j & 1) ? negative : positive);
        if (!checkForm(dropped)) return false;
    }
    return true;
}

void visit(int bit) {
    ++nodes;
    int score = solve(false);
    if (score >= 5) { pruned += Int(1) << (bit+1); return; }
    if (bit < 0) {
        ++words[score];
        if (!negative) return;
        if (!checkPlan(score)) {
            ++retries;
            assert(solve(true) == score);
            assert(checkPlan(score));
        }
        return;
    }
    Mask u = Mask(1) << bit;
    positive |= u; visit(bit-1); positive ^= u;
    negative |= u; visit(bit-1); negative ^= u;
}
} // namespace

int main() {
    int n = 0;
    for (int i=0; i<7; ++i) for (int j=i+1; j<7; ++j) for (int k=j+1; k<7; ++k) {
        triple[i][j][k]=triple[j][k][i]=triple[k][i][j]=
        triple[j][i][k]=triple[i][k][j]=triple[k][j][i]=Mask(1)<<n++;
        sign[i][j][k]=sign[j][k][i]=sign[k][i][j]=1;
        sign[j][i][k]=sign[i][k][j]=sign[k][j][i]=-1;
    }
    assert(n == 35);
    for (int a=0; a<7; ++a) for (int b=a; b<7; ++b)
        for (int j=0; j<7; ++j) for (int k=0; k<7; ++k)
            for (int i=a; i<=b; ++i) group[a][b][j][k] |= triple[i][j][k];
    positive = Mask(1)<<34;
    visit(33);
    Int total = pruned;
    std::cout << "survivors by loss";
    for (Int w : words) { total += w; std::cout << ' ' << w; }
    assert(total == (Int(1)<<34));
    std::cout << "\nnodes " << nodes << ", pruned words " << pruned
              << ", retries " << retries << ", matrix tests " << matrices
              << ", small supports " << small << '\n';
}
