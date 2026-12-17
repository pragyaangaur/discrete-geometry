// Exact verification for seven steps in dimension four. Compile with C++17 and assertions.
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
Mask triple[7][7][7], group[7][7][7][7][7], negative, positive;
int sign[7][7][7];
int planar[7][7][7][7], spatial[7][7][7], peel[7][7][7][7], cut[7][7][7];
int outer[7][7], first[7][7];
unsigned tie;
Int nodes, pruned, words[4], matrices, small, retries;

int sizeOf(Mask m) { return __builtin_popcountll(m); }
int loss(Mask m) {
    return std::min(sizeOf(m & negative), sizeOf(m & positive));
}
int choose(int a, int b, int left, int right) {
    return left > right || (left == right && !(tie & 1)) ? a : b;
}

// Maximize the guaranteed number of omissions over both endpoint choices.
int plane(int a, int b, int k, int h) {
    if (b-a < 2) return 0;
    int& ans = planar[a][b][k][h];
    if (ans >= 0) return ans;
    int l = loss(group[a+1][b][a][k][h]) + plane(a+1,b,k,h);
    int r = loss(group[a][b-1][b][k][h]) + plane(a,b-1,k,h);
    peel[a][b][k][h] = choose(a,b,l,r);
    return ans = std::max(l,r);
}
int space(int a, int b, int h) {
    if (b-a < 3) return 0;
    int& ans = spatial[a][b][h];
    if (ans >= 0) return ans;
    int l = plane(a+1,b,a,h) + space(a+1,b,h);
    if (l >= 4) return ans = l;
    int r = plane(a,b-1,b,h) + space(a,b-1,h);
    cut[a][b][h] = l > r || (l == r && !(tie & 2)) ? a : b;
    return ans = std::max(l,r);
}
int four(int a, int b) {
    if (b-a < 4) return 0;
    int& ans = outer[a][b];
    if (ans >= 0) return ans;
    int l = space(a+1,b,a) + four(a+1,b);
    if (l >= 4) return ans = l;
    int r = space(a,b-1,b) + four(a,b-1);
    first[a][b] = l > r || (l == r && !(tie & 4)) ? a : b;
    return ans = std::max(l,r);
}
int solve(unsigned right) {
    tie = right;
    for (auto& r : outer) for (auto& e : r) e = -1;
    for (auto& t : spatial) for (auto& r : t) for (auto& e : r) e = -1;
    for (auto& u : planar) for (auto& t : u)
        for (auto& r : t) for (auto& e : r) e = -1;
    return four(0,6);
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
    if (sizeOf(dropped) >= 4) { ++small; return true; }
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
    int lo=0, hi=6, tally=0;
    Mask used=0;
    while (hi-lo >= 4) {
        int h = first[lo][hi];
        assert(h == lo || h == hi);
        if (h == lo) ++lo; else --hi;
        int a=lo, b=hi;
        while (b-a >= 3) {
            int k = cut[a][b][h];
            assert(k == a || k == b);
            if (k == a) ++a; else --b;
            int i=a, j=b;
            while (j-i >= 2) {
                int z = peel[i][j][k][h];
                assert(z == i || z == j);
                if (z == i) ++i; else --j;
                Mask m = group[i][j][z][k][h];
                assert(!(used & m) && sizeOf(m) == j-i+1);
                used |= m;
                tally += loss(m);
                if (loss(m)) mixed.push_back(m);
            }
        }
    }
    assert(tally == score && mixed.size() <= 3);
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
    int score = solve(0);
    if (score >= 4) { pruned += Int(1) << (bit+1); return; }
    if (bit < 0) {
        ++words[score];
        if (!negative) return;
        if (!checkPlan(score)) {
            ++retries;
            bool ok=false;
            for (unsigned t=1; t<8; ++t) {
                assert(solve(t) == score);
                if (checkPlan(score)) { ok=true; break; }
            }
            assert(ok);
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
            for (int h=0; h<7; ++h) for (int i=a; i<=b; ++i) {
                int rest[7], len=0;
                for (int t=0; t<7; ++t)
                    if (t!=h && t!=i && t!=j && t!=k) rest[len++]=t;
                if (len == 3) group[a][b][j][k][h] |= triple[rest[0]][rest[1]][rest[2]];
            }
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
