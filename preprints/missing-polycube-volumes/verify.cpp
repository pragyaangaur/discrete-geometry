// Compile with c++ -O3 -std=c++17 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Pt = pair<int, int>;
using Poly = vector<Pt>;
using P3 = array<int, 3>;
Pt operator+(Pt a, Pt b) { return {a.first + b.first, a.second + b.second}; }
Pt operator-(Pt a, Pt b) { return {a.first - b.first, a.second - b.second}; }
int det(Pt p, Pt q) { return p.first * q.second - p.second * q.first; }
Poly hull(Poly v) {
  sort(v.begin(), v.end());
  v.erase(unique(v.begin(), v.end()), v.end());
  if (v.size() < 3)
    return v;
  Poly p;
  for (int pass = 0; pass < 2; pass++) {
    int start = p.size();
    for (auto a : v) {
      while ((int)p.size() >= start + 2 &&
             det(p.back() - p[p.size() - 2], a - p.back()) <= 0)
        p.pop_back();
      p.push_back(a);
    }
    p.pop_back();
    reverse(v.begin(), v.end());
  }
  return p;
}
int area(const Poly &p) {
  int a = 0;
  for (int i = 1; i < (int)p.size(); i++)
    a += det(p[i - 1], p[i]);
  return a + det(p.back(), p.front());
}
P3 diff(P3 a, P3 b) { return {a[0] - b[0], a[1] - b[1], a[2] - b[2]}; }
P3 cross3(P3 a, P3 b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}
int dot3(P3 a, P3 b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
// Six times the hull volume after adding the unit cube.
// For each primitive supporting plane, sum the corresponding pyramid
// using doubled area after dropping one nonzero normal coordinate.
int volume(const vector<P3> &p) {
  int n = p.size(), v = 6;
  for (int c = 0; c < 3; c++) {
    Poly face;
    int l = p[0][c], r = l;
    for (auto a : p) {
      face.push_back({a[(c + 1) % 3], a[(c + 2) % 3]});
      l = min(l, a[c]);
      r = max(r, a[c]);
    }
    v += 6 * (r - l) + 3 * area(hull(face));
  }
  set<array<int, 4>> planes;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++) {
        auto a = cross3(diff(p[j], p[i]), diff(p[k], p[i]));
        int g = gcd(a[0], gcd(a[1], a[2]));
        if (!g)
          continue;
        for (auto &x : a)
          x /= g;
        int d = dot3(a, p[i]), h = d - dot3(a, p[0]);
        if (!h)
          continue;
        if (h < 0) {
          h = -h;
          d = -d;
          for (auto &x : a)
            x = -x;
        }
        if (!planes.insert({a[0], a[1], a[2], d}).second)
          continue;
        bool ok = true;
        for (auto b : p)
          if (dot3(a, b) > d) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        int c = a[0] ? 0 : (a[1] ? 1 : 2);
        Poly face;
        for (auto b : p)
          if (dot3(a, b) == d)
            face.push_back({b[(c + 1) % 3], b[(c + 2) % 3]});
        long long num = 1LL * area(hull(face)) * h;
        assert(num % a[c] == 0);
        v += num / abs(a[c]);
      }
  return v;
}
struct Layer {
  Poly p;
  int w, h, d, A, n;
};
int N, M, H;
vector<Layer> L;
// Twice the mixed area gain. The axis edges of the added unit square
// contribute exactly the increase in the sum of the two widths.
int mixed(const Poly &p, const Poly &u, int increase) {
  int e = increase;
  for (int i = 0; i < (int)p.size(); i++) {
    auto v = p[(i + 1) % p.size()] - p[i];
    int ext = 0;
    for (auto q : u)
      ext = max(ext, det(q - p[i], v));
    e += ext;
  }
  return e;
}
struct Move {
  int id, x, y, left, right, el, er, lower;
};
vector<vector<Move>> moves;
vector<bool> ready;
long long nodes, leaves, hits;
int target;
int cost(int l, int r) { return l + r + int(l + r > 0); }
// All possible next polygons in relative coordinates. Bounding intervals
// must overlap because the original set has a vertical adjacency.
void prepare(int i) {
  if (ready[i])
    return;
  ready[i] = true;
  auto &s = L[i];
  for (int j = 0; j < (int)L.size(); j++) {
    auto &t = L[j];
    int cap = M - 3 * (s.d + t.d);
    if (cap < 0 || abs(s.A - t.A) > cap)
      continue;
    int dx = abs(s.w - t.w), dy = abs(s.h - t.h);
    if (2 * (dx + dy) > cap)
      continue;
    for (int x = max(1 - t.w, s.w - H); x <= min(s.w - 1, H - t.w); x++) {
      int w = max(s.w, x + t.w) - min(0, x);
      if (2 * (2 * w - s.w - t.w + dy) > cap)
        continue;
      for (int y = max(1 - t.h, s.h - H); y <= min(s.h - 1, H - t.h); y++) {
        int h = max(s.h, y + t.h) - min(0, y);
        if (2 * (2 * w - s.w - t.w + 2 * h - s.h - t.h) > cap)
          continue;
        if (i == j && !x && !y)
          continue;
        Poly u = s.p;
        for (auto b : t.p)
          u.push_back(b + Pt{x, y});
        int A = area(hull(u)) + 2 * (w + h - 1);
        int l = A - s.A, r = A - t.A;
        assert(l >= 0 && r >= 0);
        if (cost(l, 0) + cost(r, 0) > cap)
          continue;
        int el = mixed(s.p, u, w + h - s.w - s.h);
        for (auto &p : u)
          p = p - Pt{x, y};
        int er = mixed(t.p, u, w + h - t.w - t.h);
        if (l + r + el + er <= cap)
          moves[i].push_back({j, x, y, l, r, el, er, l + r + er + 3 * t.d});
      }
    }
  }
  sort(moves[i].begin(), moves[i].end(),
       [](Move a, Move b) { return a.lower < b.lower; });
}
struct Run {
  int id, x, y, z, len;
};
vector<Run> path;
// The support envelope of the interfaces revises the local slab bound.
int gap(int i, int x, int y) {
  int loss = 0;
  int z[32], p[32], st[32];
  assert(path.size() < 30);
  for (int c = 0; c < 4; c++) {
    auto value = [&](int a, int b, int t) {
      return c == 0 ? -a : c == 1 ? a + L[t].w : c == 2 ? -b : b + L[t].h;
    };
    int n = 0, pre = -1000;
    for (auto &u : path) {
      int v = value(u.x, u.y, u.id);
      z[n] = u.z;
      p[n] = max(pre, v);
      pre = v;
      n++;
    }
    z[n] = path.back().z + path.back().len;
    p[n] = max(pre, value(x, y, i));
    int k = 0;
    for (int j = 0; j <= n; j++) {
      if (j)
        loss -= (p[j] + p[j - 1]) * (z[j] - z[j - 1]);
      while (k >= 2) {
        int l = st[k - 2], r = st[k - 1];
        if ((p[r] - p[l]) * (z[j] - z[r]) > (p[j] - p[r]) * (z[r] - z[l]))
          break;
        k--;
      }
      st[k++] = j;
    }
    for (int j = 1; j < k; j++) {
      int l = st[j - 1], r = st[j];
      loss += (p[l] + p[r]) * (z[r] - z[l]);
    }
  }
  return 3 * loss;
}
// Keep only the vertices in the first and last copies of each run.
int exact() {
  vector<P3> v;
  for (auto [id, x, y, z, len] : path)
    for (auto [a, b] : L[id].p) {
      v.push_back({x + a, y + b, z});
      if (len > 1)
        v.push_back({x + a, y + b, z + len - 1});
    }
  return volume(v) - 6 * N;
}
// All preceding runs have paid the local bound. The current run owes
// the incoming area increase and at least the incoming mixed term.
// Recompute the prefix support correction rather than accumulating it.
void visit(int i, int x, int y, int z, int rem, int budget, int incoming,
           int em, int xl, int xr, int yl, int yr) {
  nodes++;
  auto &s = L[i];
  int left = H - z;
  if (rem < left || budget < 3 * s.d + (incoming + em))
    return;
  // Remaining differences of doubled areas cannot exceed available cost.
  if (2 * rem > left * (s.A + budget - 3 * s.d) ||
      2 * rem < left * (s.A - budget + 2 * s.d))
    return;
  int per = 3 * s.d + (incoming + em);
  for (int len = 1;
       len <= left && len * per <= budget && rem - len * s.n >= left - len;
       len++) {
    if (len == left && len * s.n != rem)
      continue;
    path.push_back({i, x, y, z, len});
    if (len == left) {
      if (xr - xl >= 2 && yr - yl >= 2) {
        leaves++;
        if (exact() == M) {
          hits++;
          if (hits <= 2) {
            cerr << "hit " << N << " " << M << " H " << H << "\n";
            for (auto [id, a, b, c, r] : path) {
              cerr << r << " x ";
              for (auto p : L[id].p)
                cerr << a + p.first << "," << b + p.second << " ";
              cerr << "\n";
            }
          }
        }
      }
    } else if (budget - len * per >= 1) {
      prepare(i);
      for (auto [j, u, v, l, r, el, er, lower] : moves[i]) {
        if (lower > budget - len * per)
          break;
        int b = budget - len * (3 * s.d + (incoming + l + max(em, el)));
        auto &t = L[j];
        if (b < 3 * t.d + (r + er))
          continue;
        int X = x + u, Y = y + v;
        if (path.size() > 1 && gap(j, X, Y) > b - (3 * t.d + r + er))
          continue;
        int m = min(xl, X), w = max(xr, X + t.w), n = min(yl, Y),
            h = max(yr, Y + t.h);
        if (w - m > H || h - n > H)
          continue;
        visit(j, X, Y, z + len, rem - len * s.n, b, r, er, m, w, n, h);
      }
    }
    path.pop_back();
  }
}
vector<Pt> dirs, chain;
int bound;
// Choose a multiset of primitive non-axis edges. Positive and negative
// travel in each coordinate must each equal the corresponding span.
void generate(int idx, int d, int xp, int xn, int yp, int yn) {
  int w0 = 1 + max(xp, xn), h0 = 1 + max(yp, yn);
  int lim = (2 * N + H * M - (3 * H - 1) * d) / (2 * H);
  for (int w = w0; w <= min(H, lim); w++)
    for (int h = h0; h <= min(H, lim + 1 - w); h++) {
      Poly e = chain;
      for (Pt a : Poly{{w - 1 - xp, 0},
                       {0, h - 1 - yp},
                       {xn + 1 - w, 0},
                       {0, yn + 1 - h}})
        if (a != Pt{0, 0})
          e.push_back(a);
      auto half = [](Pt v) {
        return v.second < 0 || (!v.second && v.first < 0);
      };
      sort(e.begin(), e.end(), [&](Pt a, Pt b) {
        return half(a) != half(b) ? half(a) < half(b) : det(a, b) > 0;
      });
      Pt p{0, 0};
      Poly pts = {p};
      int x = 0, y = 0;
      for (auto b : e) {
        p = p + b;
        pts.push_back(p);
        x = min(x, p.first);
        y = min(y, p.second);
      }
      assert(p == Pt(0, 0));
      for (auto &a : pts)
        a = a - Pt{x, y};
      auto v = hull(pts);
      int A = area(v) + 2 * (w + h - 1);
      assert((A - d) % 2 == 0);
      int n = (A - d) / 2;
      if (n > N - H + 1 || abs(A * H - 2 * N) > H * M - (3 * H - 1) * d)
        continue;
      L.push_back({v, w, h, d, A, n});
    }
  for (int j = idx; j < (int)dirs.size(); j++) {
    auto [x, y] = dirs[j];
    int add = abs(x) + abs(y) - 1;
    if (d + add > bound)
      break;
    chain.push_back({x, y});
    generate(j, d + add, xp + max(0, x), xn + max(0, -x), yp + max(0, y),
             yn + max(0, -y));
    chain.pop_back();
  }
}
void run() {
  L.clear();
  moves.clear();
  ready.clear();
  generate(0, 0, 0, 0, 0, 0);
  moves.resize(L.size());
  ready.resize(L.size());

  for (int i = 0; i < (int)L.size(); i++) {
    auto &s = L[i];
    if (s.w > s.h)
      continue;
    bool first = true;
    for (int a : {0, 1})
      for (int b : {0, 1}) {
        Poly v;
        for (auto [x, y] : s.p)
          v.push_back({a ? s.w - 1 - x : x, b ? s.h - 1 - y : y});
        if (hull(v) < s.p)
          first = false;
      }
    if (first) {
      visit(i, 0, 0, 0, N, M, 0, 0, 0, s.w, 0, s.h);
    }
  }
}
int main(int argc, char **argv) {
  if (argc != 3) {
    cerr << "Usage: verify n m\n";
    return 2;
  }
  bool found = false;
  target = atoi(argv[1]);
  int m = atoi(argv[2]);
  assert(5 <= target && target <= 144 && m >= 1 && m <= 19 && m % 3 != 0);
  for (int k = 0; 6 * k < m; k++) {
    N = target + k;
    M = m - 6 * k;
    bound = max(0, (M - 2) / 3);
    dirs.clear();
    for (int c = 1; c <= bound; c++)
      for (int x = 1; x <= c; x++) {
        int y = c + 1 - x;
        if (gcd(x, y) == 1)
          for (int a : {x, -x})
            for (int b : {y, -y})
              dirs.push_back({a, b});
      }
    nodes = leaves = hits = 0;
    for (H = 2; H <= target - 2; H++) {
      if (H * H * H < N)
        continue;
      run();
    }
    found |= hits > 0;
    cout << N << " " << M << " " << nodes << " " << leaves << " " << hits
         << endl;
  }
  return found ? 1 : 0;
}
