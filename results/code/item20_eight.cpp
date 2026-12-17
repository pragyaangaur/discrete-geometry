// Exact verification for eight spatial steps. Compile with C++17 and assertions.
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
using Matrix = std::array<std::array<__int128, 8>, 8>;
Mask triple[8][8][8], group[8][8][8][8], negative, positive;
int sign[8][8][8];
int planar[8][8][8], spatial[8][8], peel[8][8][8], cut[8][8];
unsigned tie;
Int nodes, pruned, words[10], matrices, small, retries;

int sizeOf(Mask m) { return __builtin_popcountll(m); }
int loss(Mask m) {
    return std::min(sizeOf(m & negative), sizeOf(m & positive));
}
int choose(int a, int b, int left, int right) {
    return left > right || (left == right && !(tie & 1)) ? a : b;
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
    if (l >= 10) return ans = l;  // Already enough to prune.
    int r = plane(a,b-1,b) + space(a,b-1);
    cut[a][b] = l > r || (l == r && !(tie & 2)) ? a : b;
    return ans = std::max(l,r);
}
int solve(unsigned right) {
    tie = right;
    for (auto& row : spatial) for (auto& e : row) e = -1;
    for (auto& slab : planar) for (auto& row : slab) for (auto& e : row) e = -1;
    return space(0,7);
}

// Newton identities for det(t I - H). Count sign changes ignoring zero.
int variations(const Matrix& h) {
    Matrix p{};
    for (int i=0; i<8; ++i) p[i][i] = 1;
    __int128 trace[9]{}, c[9]{1};
    int last = 1, changes = 0;
    for (int k=1; k<=8; ++k) {
        Matrix q{};
        for (int i=0; i<8; ++i)
            for (int j=0; j<8; ++j)
                for (int l=0; l<8; ++l) q[i][j] += p[i][l]*h[l][j];
        p = q;
        for (int i=0; i<8; ++i) trace[k] += p[i][i];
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
    if (sizeOf(dropped) >= 10) { ++small; return true; }
    ++matrices;
    int c[8][8][8]{};
    for (int i=0; i<8; ++i) for (int k=0; k<8; ++k) for (int l=k+1; l<8; ++l) {
        Mask m = triple[i][k][l];
        if (!(m & dropped))
            c[i][k][l] = sign[i][k][l] * ((negative & m) ? -1 : 1);
    }
    Matrix h{};
    for (int i=0; i<8; ++i) for (int j=0; j<8; ++j) {
        for (int k=0; k<8; ++k) for (int l=k+1; l<8; ++l)
            h[i][j] += c[i][k][l]*c[j][k][l];
        h[i][j] *= 5;
        if (i == j) h[i][j] -= 233;
    }
    return variations(h) <= 2;
}

bool checkPlan(int score) {
    std::vector<Mask> mixed;
    int a=0, b=7, tally=0;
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
    assert(tally == score && mixed.size() <= 9);
    for (unsigned v=0; v<(1u << mixed.size()); ++v) {
        Mask dropped = 0;
        for (unsigned j=0; j<mixed.size(); ++j)
            dropped |= mixed[j] & ((v >> j & 1) ? negative : positive);
        if (!checkForm(dropped)) return false;
    }
    return true;
}

// Three-term Grassmann-Pluecker relations for each one-index contraction.
struct Test {
    Mask a, b, c;
    bool reject() const {
        int x = __builtin_parityll(negative & a);
        return x != __builtin_parityll(negative & b) && x == __builtin_parityll(negative & c);
    }
};
std::vector<Test> test[56];
Int invalid;
void visit(int bit) {
    if (bit < 54) for (auto& t : test[bit+1]) if (t.reject()) {
        invalid += Int(1) << (bit+1);
        return;
    }

    ++nodes;
    int score = solve(0);
    if (score >= 10) { pruned += Int(1) << (bit+1); return; }
    if (bit < 0) {
        ++words[score];
        if (!negative) return;
        if (!checkPlan(score)) {
            ++retries;
            bool ok=false;
            for (unsigned t=1; t<4; ++t) {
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
    for (int i=0; i<8; ++i) for (int j=i+1; j<8; ++j) for (int k=j+1; k<8; ++k) {
        triple[i][j][k]=triple[j][k][i]=triple[k][i][j]=
        triple[j][i][k]=triple[i][k][j]=triple[k][j][i]=Mask(1)<<n++;
        sign[i][j][k]=sign[j][k][i]=sign[k][i][j]=1;
        sign[j][i][k]=sign[i][k][j]=sign[k][j][i]=-1;
    }
    assert(n == 56);
    for (int a=0; a<8; ++a) for (int b=a; b<8; ++b)
        for (int j=0; j<8; ++j) for (int k=0; k<8; ++k)
            for (int i=a; i<=b; ++i) group[a][b][j][k] |= triple[i][j][k];
    for (int i=0; i<8; ++i)
        for (int a=0; a<8; ++a) for (int b=a+1; b<8; ++b)
            for (int c=b+1; c<8; ++c) for (int d=c+1; d<8; ++d) {
                if (i==a || i==b || i==c || i==d) continue;
                Mask x=triple[i][a][b]|triple[i][c][d];
                Mask y=triple[i][a][c]|triple[i][b][d];
                Mask z=triple[i][a][d]|triple[i][b][c];
                test[__builtin_ctzll(x|y|z)].push_back({x,y,z});
            }
    positive = Mask(1)<<55;
    visit(54);
    Int total = pruned+invalid;
    std::cout << "survivors by loss";
    for (Int w : words) { total += w; std::cout << ' ' << w; }
    assert(total == (Int(1)<<55));
    std::cout << "\nnodes " << nodes << ", invalid " << invalid << ", pruned words " << pruned
              << ", retries " << retries << ", matrix tests " << matrices
              << ", small supports " << small << '\n';
}
