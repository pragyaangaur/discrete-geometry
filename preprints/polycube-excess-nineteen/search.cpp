// Exhaustive upper list for excess nineteen. Compile with c++ -O3 -std=c++17.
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
  long long mask;
  int n, A, d, box;
};
struct Edge {
  int to, weight, left, right;
};
vector<Layer> layers;
vector<vector<Edge>> edges;
int a, b, h;
long long boxMask(int x, int y) { return 1LL << (x + a * y); }
int doubled(const Poly &p) {
  int x0 = a, x1 = 0, y0 = b, y1 = 0;
  for (auto [x, y] : p) {
    x0 = min(x0, x);
    x1 = max(x1, x);
    y0 = min(y0, y);
    y1 = max(y1, y);
  }
  return area(p) + 2 * (1 + x1 - x0 + y1 - y0);
}
void rows(int y, long long m) {
  if (b == 7 && a * y - __builtin_popcountll(m) > 9)
    return;
  if (y < b) {
    rows(y + 1, m);
    for (int x = 0; x < a; x++) {
      long long t = m;
      for (int j = x; j < a; j++) {
        t |= boxMask(j, y);
        rows(y + 1, t);
      }
    }
    return;
  }
  if (!m)
    return;
  Poly v;
  int box = 0;
  for (int y = 0; y < b; y++)
    for (int x = 0; x < a; x++)
      if (m & boxMask(x, y)) {
        v.push_back({x, y});
        box |= (x == 0) + 2 * (x == a - 1) + 4 * (y == 0) + 8 * (y == b - 1);
      }
  int n = v.size();
  auto p = hull(v);
  int A = doubled(p), d = A - 2 * n;
  if (d > 5 || (b == 7 && 2 * a * b - A + 3 * d > 19))
    return;
  if (b == 6 && 2 * a * b - A + 3 * d > 19 &&
      d + 4 - __builtin_popcount(box) > 1)
    return;
  layers.push_back({p, m, n, A, d, box});
}
void build() {
  layers.clear();
  rows(0, 0);
  edges.assign(layers.size(), {});
  for (int i = 0; i < (int)layers.size(); i++)
    for (int j = 0; j <= i; j++) {
      auto &s = layers[i], &t = layers[j];
      if (!(s.mask & t.mask))
        continue;
      int cap = 19 - 3 * (s.d + t.d);
      if (abs(s.A - t.A) > cap)
        continue;
      Poly v = s.p;
      v.insert(v.end(), t.p.begin(), t.p.end());
      int U = doubled(hull(v)), l = U - s.A, r = U - t.A;
      if (l + r + (l > 0) + (r > 0) > cap)
        continue;
      edges[i].push_back({j, l + r, l, r});
      if (i != j)
        edges[j].push_back({i, l + r, r, l});
    }
}
vector<P3> points;
long long checks;
set<array<int, 5>> answers;
void visit(int i, int z, int n, int spent, int in, int box, bool full,
           int starts) {
  auto &s = layers[i];
  n += s.n;
  box |= s.box;
  full |= (s.n == a * b);
  int mark = points.size();
  for (auto [x, y] : s.p)
    points.push_back({x, y, z});
  if (h >= 6 && !full && spent + 2 * a * b - s.A > 19) {
    if (h == 7) {
      points.resize(mark);
      return;
    }
    for (int t = 0; t <= z; t++) {
      int sides = 0;
      for (auto p : points)
        if (p[2] == t)
          sides |= (p[0] == 0) + 2 * (p[0] == a - 1) + 4 * (p[1] == 0) +
                   8 * (p[1] == b - 1);
      if (__builtin_popcount(sides) < 3) {
        points.resize(mark);
        return;
      }
    }
  }
  if (z + 1 == h) {
    if (box == 15 && (h < 7 || full) && starts <= i) {
      checks++;
      int m = volume(points) - 6 * n;
      if (m % 6 == 1)
        if (m <= 19)
          answers.insert({m, a, b, h, a * b * h - n});
    }
  } else {
    for (auto [j, w, l, r] : edges[i]) {
      int next = spent + w + (in > 0 || l > 0) + 3 * layers[j].d;
      if (next + (r > 0) <= 19)
        visit(j, z + 1, n, next, r, box, full, starts);
    }
  }
  points.resize(mark);
}
int main() {
  for (a = 2; a <= 7; a++)
    for (b = a; b <= 7; b++) {
      build();
      for (h = b; h <= 7; h++) {
        checks = 0;
        for (int i = 0; i < (int)layers.size(); i++)
          visit(i, 0, 0, 3 * layers[i].d, 0, 0, false, i);
        cerr << a << " " << b << " " << h << " " << layers.size() << " "
             << checks << endl;
      }
    }
  for (auto [m, x, y, z, r] : answers)
    cout << m << " " << x << " " << y << " " << z << " " << r << "\n";
}
