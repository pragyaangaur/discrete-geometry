// Independent coverage audit for Paper 136. Requires C++17, assertions enabled.
#ifdef NDEBUG
#error "Enable assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Perm = array<int, 8>;
using Row = array<int, 35>;
using Tri = array<int, 3>;
const Perm identity{0, 1, 2, 3, 4, 5, 6, 7};
vector<Tri> triangles;
int face_id[8][8][8], triple_id[8][8][8];
Bits bit(int i) { return Bits(1) << i; }
int first(Bits x) {
    assert(x);
    return __builtin_ctzll(x);
}
Bits edge(int i, int j) { return bit(8 * min(i, j) + max(i, j)); }
Bits face(int i, int j, int k) {
    assert(i != j && j != k && k != i);
    return bit(face_id[i][j][k]);
}
int parity(int i, int j, int k) { return (i - j) * (j - k) * (k - i) > 0 ? 1 : -1; }
Bits edge_sets[56], vertices[56];
Bits switches[128];
void init() {
    int pos = 0;
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++)
            for (int k = j + 1; k < 8; k++) {
                int id = triangles.size();
                triangles.push_back({i, j, k});
                edge_sets[id] = edge(i, j) | edge(i, k) | edge(j, k);
                vertices[id] = bit(i) | bit(j) | bit(k);
                Tri t{i, j, k};
                do {
                    face_id[t[0]][t[1]][t[2]] = id;
                    if (k < 7)
                        triple_id[t[0]][t[1]][t[2]] = pos;
                } while (next_permutation(t.begin(), t.end()));
                if (k < 7) {
                    for (int m = 0; m < 128; m++)
                        if (__builtin_parityll(m & vertices[id]))
                            switches[m] |= bit(pos);
                    pos++;
                }
            }
    assert(pos == 35 && triangles.size() == 56);
}
Bits rename_faces(Bits f, const Perm &p) {
    Bits g = 0;
    for (; f; f &= f - 1) {
        auto [i, j, k] = triangles[first(f)];
        g |= face(p[i], p[j], p[k]);
    }
    return g;
}

// All labelled spheres on the first n vertices. Replace a triangle,
// quadrilateral or pentagon disk by the cone on its boundary.
unordered_set<Bits> grow(const unordered_set<Bits> &prev, int n) {
    unordered_set<Bits> out;
    for (Bits f : prev) {
        auto insert_disk = [&](Bits patch, int size) {
            Bits boundary = 0, vs = 0;
            for (Bits q = patch; q; q &= q - 1) {
                boundary ^= edge_sets[first(q)];
                vs |= vertices[first(q)];
            }
            if (__builtin_popcountll(vs) != size + 2 || __builtin_popcountll(boundary) != size + 2)
                return;
            Bits g = f ^ patch;
            int deg[8] = {};
            for (Bits q = boundary; q; q &= q - 1) {
                int k = first(q), i = k / 8, j = k % 8;
                deg[i]++;
                deg[j]++;
                g |= face(i, j, n);
            }
            for (int i = 0; i < n; i++)
                if ((vs & bit(i)) && deg[i] != 2)
                    return;
            for (int i = 0; i <= n; i++) {
                auto p = identity;
                swap(p[i], p[n]);
                out.insert(rename_faces(g, p));
            }
        };
        for (Bits i = f; i; i &= i - 1) {
            Bits a = bit(first(i));
            insert_disk(a, 1);
            for (Bits j = i ^ a; j; j &= j - 1) {
                Bits b = bit(first(j));
                insert_disk(a | b, 2);
                for (Bits k = j ^ b; k; k &= k - 1)
                    insert_disk(a | b | bit(first(k)), 3);
            }
        }
    }
    return out;
}

// Assign opposite directions across each shared edge.
vector<Tri> orient(Bits f) {
    vector<Tri> result;
    int direction[8][8] = {};
    while (f) {
        bool added = false;
        for (Bits b = f; b; b &= b - 1) {
            auto [i, j, k] = triangles[first(b)];
            int value = direction[i][j] + direction[j][k] + direction[k][i];
            if (!result.empty() && !value)
                continue;
            if (value > 0)
                swap(j, k);
            for (auto [u, v] : {pair{i, j}, pair{j, k}, pair{k, i}}) {
                assert(direction[u][v] <= 0);
                direction[u][v]++;
                direction[v][u]--;
            }
            result.push_back({i, j, k});
            f ^= bit(first(b));
            added = true;
        }
        assert(added);
    }
    for (auto &r : direction)
        for (int x : r)
            assert(!x);
    return result;
}

struct Tree {
    array<int, 7> parent;
    vector<Perm> aut;
    array<int, 7> cut{};
    int mandatory = 0;
    Row contribution[8][8][8]{};
    Bits graph(const Perm &p) const {
        Bits g = 0;
        for (int i = 0; i < 7; i++)
            g |= edge(p[i + 1], p[parent[i]]);
        return g;
    }
    void build(istream &in, unordered_set<Bits> &all) {
        int degree[8] = {}, path[8] = {};
        for (int i = 0; i < 7; i++) {
            int &p = parent[i];
            in >> p;
            assert(in && 0 <= p && p <= i);
            degree[p]++;
            degree[i + 1]++;
            path[i + 1] = path[p] | bit(i);
        }
        auto perm = identity;
        do {
            Bits g = graph(perm);
            all.insert(g);
            if (g == graph(identity))
                aut.push_back(perm);
        } while (next_permutation(perm.begin(), perm.end()));
        for (int i = 0; i < 8; i++) {
            if (degree[i] <= 2)
                mandatory |= bit(i);
            for (int j = 0; j < 7; j++)
                if (path[i] & bit(j))
                    cut[j] |= bit(i);
        }
        // Choose one path edge at each vertex, keeping distinct triples.
        for (auto t : triangles)
            do {
                auto [i, j, k] = t;
                auto &c = contribution[i][j][k];
                for (int u = path[i]; u; u &= u - 1)
                    for (int v = path[j] & ~bit(first(u)); v; v &= v - 1)
                        for (int w = path[k] & ~(bit(first(u)) | bit(first(v))); w; w &= w - 1) {
                            int a = first(u), b = first(v), d = first(w);
                            c[triple_id[a][b][d]] += parity(a, b, d);
                        }
            } while (next_permutation(t.begin(), t.end()));
    }
};

// Class indexing by labelled support and the minimum negative-entry
// mask over all 128 sign vectors. For each reference word store ALL
// orders compatible with its vertex signatures. A query needs only one.
struct Key {
    Bits support, negative;
    bool operator==(const Key &k) const { return support == k.support && negative == k.negative; }
};
struct Hash {
    size_t operator()(Key k) const { return k.support * 0x9e3779b97f4a7c15ULL + k.negative; }
};
unordered_map<Key, int, Hash> reference;
vector<bool> hit;
void index_row(const Row &c, int id) {
    array<array<int, 7>, 7> sig{};
    int slot = 0;
    for (auto [i, j, k] : triangles) {
        if (k == 7)
            continue;
        if (!c[slot++])
            continue;
        // The sorted pair-incidence counts, including the diagonal,
        // are unaffected by signs and are equivariant under relabelling.
        for (int a : {i, j, k})
            for (int b : {i, j, k})
                sig[a][b]++;
    }
    for (auto &r : sig)
        sort(r.begin(), r.end());
    array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
    stable_sort(p.begin(), p.end(), [&](int i, int j) { return sig[i] < sig[j]; });
    do {
        Bits mask = 0, negative = 0;
        slot = 0;
        for (auto [i, j, k] : triangles)
            if (k < 7) {
                int a = p[i], b = p[j], d = p[k];
                int y = c[triple_id[a][b][d]] * parity(a, b, d);
                if (y)
                    mask |= bit(slot);
                if (y < 0)
                    negative |= bit(slot);
                slot++;
            }
        Bits best = negative;
        for (Bits s : switches)
            best = min(best, negative ^ (s & mask));
        Key key{mask, best};
        if (id < 0) {
            auto it = reference.find(key);
            assert(it != reference.end());
            hit[it->second] = true;
            return;
        }
        auto res = reference.emplace(key, id);
        assert(res.second || res.first->second == id);
        int start = 0;
        while (start < 7) {
            int stop = start + 1;
            while (stop < 7 && sig[p[start]] == sig[p[stop]])
                stop++;
            if (next_permutation(p.begin() + start, p.begin() + stop))
                break;
            start = stop;
        }
        if (start == 7)
            break;
    } while (true);
}

array<Tree, 23> trees;
array<unordered_set<Bits>, 23> doubled;
long long candidates = 0, exceptions = 0;
void load() {
    ifstream input("inputs.txt");
    unordered_set<Bits> all;
    for (auto &tree : trees)
        tree.build(input, all);
    // Cayley's formula counts every labelled tree exactly once.
    assert(all.size() == 262144);
    ifstream words("classes.txt");
    string word;
    while (words >> word) {
        assert(word.size() == 35);
        Row r;
        for (int i = 0; i < 35; i++) {
            assert('0' <= word[i] && word[i] <= '2');
            r[i] = word[i] - '1';
        }
        index_row(r, hit.size());
        hit.push_back(false);
    }
    assert(hit.size() == 108759);
    ifstream in("double_faces.txt");
    int z, n = 0;
    while (in >> z) {
        assert(0 <= z && z < 23);
        for (int p : trees[z].parent) {
            int x;
            in >> x;
            assert(in && x == p);
        }
        int size;
        in >> size;
        assert(in && size >= 4 && size <= 12);
        Bits f = 0;
        int arcs[8][8] = {};
        for (int t = 0; t < size; t++) {
            int i, j, k;
            in >> i >> j >> k;
            assert(in && min({i, j, k}) >= 0 && max({i, j, k}) < 8);
            f |= face(i, j, k);
            assert(++arcs[i][j] == 1 && ++arcs[j][k] == 1 && ++arcs[k][i] == 1);
        }
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                assert(arcs[i][j] == arcs[j][i]);
        assert(__builtin_popcountll(f) == size && doubled[z].count(f) == 0);
        for (auto &p : trees[z].aut)
            doubled[z].insert(rename_faces(f, p));
        n++;
    }
    assert(n == 10272);
    cout << "All labelled trees covered. Indexed " << hit.size() << " signed classes and " << n
         << " doubled orbits." << endl;
}

void check(Bits f) {
    auto oriented = orient(f);
    int active = 0, adj[8] = {};
    for (auto [i, j, k] : oriented) {
        active |= bit(i) | bit(j) | bit(k);
        adj[i] |= bit(j) | bit(k);
        adj[j] |= bit(i) | bit(k);
        adj[k] |= bit(i) | bit(j);
    }
    auto connected = [&](int vertices) {
        int target = vertices & active;
        if (!target)
            return false;
        int reached = bit(first(target)), todo = reached;
        while (todo) {
            int i = first(todo);
            int next = adj[i] & target & ~reached;
            reached |= next;
            todo = (todo & (todo - 1)) | next;
        }
        return reached == target;
    };
    for (int z = 0; z < 23; z++) {
        auto &tree = trees[z];
        if (tree.mandatory & ~active)
            continue;
        if (!all_of(tree.cut.begin(), tree.cut.end(),
                    [&](int x) { return connected(x) && connected(255 ^ x); }))
            continue;
        candidates++;
        Row row{};
        for (auto [i, j, k] : oriented) {
            auto &a = tree.contribution[i][j][k];
            for (int l = 0; l < 35; l++)
                row[l] += a[l];
        }
        int mx = 0;
        for (int x : row)
            mx = max(mx, abs(x));
        if (mx <= 1)
            index_row(row, -1);
        else {
            assert(mx == 2 && doubled[z].erase(f) == 1);
            exceptions++;
        }
    }
}

int main() {
    init();
    load();
    unordered_set<Bits> level{face(0, 1, 2) | face(0, 1, 3) | face(0, 2, 3) | face(1, 2, 3)};
    const int expected[] = {1, 10, 195, 5712, 223440};
    int total = 0;
    for (int n = 4; n <= 8; n++) {
        assert(level.size() == static_cast<size_t>(expected[n - 4]));
        cout << n << " active vertices, " << level.size() << " labelled spheres" << endl;
        for (int subset = 0; subset < 256; subset++)
            if (__builtin_popcount(subset) == n) {
                Perm p = identity;
                int i = 0;
                for (int j = 0; j < 8; j++)
                    if (subset & bit(j))
                        p[i++] = j;
                for (Bits f : level) {
                    check(rename_faces(f, p));
                    total++;
                }
            }
        if (n < 8)
            level = grow(level, n);
    }
    assert(total == 275226 && candidates == 2151249 && exceptions == 25584);
    assert(find(hit.begin(), hit.end(), false) == hit.end());
    for (auto &s : doubled)
        assert(s.empty());
    cout << "Verified " << total << " spheres and " << candidates << " pairs, including "
         << exceptions << " with doubled coefficients." << endl;
}
