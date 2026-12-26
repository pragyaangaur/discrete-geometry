#include <array>
#include <cmath>
#include <iostream>
#include <random>

// Search for a weight-five, seven-block difference packing of length 146.
// Score counts every repeated unsigned difference and every invalid distance.
// A zero score is a concrete witness and is independently verified elsewhere.
constexpr int v = 146;
using Block = std::array<int, 5>;
using Code = std::array<Block, 7>;
using Counts = std::array<int, v/2+1>;
int distance(int a, int b) {
    int d = std::abs(a-b);
    return std::min(d, v-d);
}
int penalty(int d, int n) {
    if (d == 0 || d == v/2) return n;
    return std::max(0, n-1);
}
void apply_block(const Block &b, int sign, Counts &counts, int &score) {
    for (int i=0; i<5; ++i) for (int j=i+1; j<5; ++j) {
        int d = distance(b[i], b[j]);
        score -= penalty(d, counts[d]);
        counts[d] += sign;
        score += penalty(d, counts[d]);
    }
}
int main() {
    std::mt19937_64 rng(20261224);
    const Code seed = {{{0,16,21,35,41}, {0,49,99,102,136}, {0,7,9,33,69},
        {0,4,31,44,83}, {0,1,30,86,97}, {0,15,38,70,116}, {0,10,22,73,90}}};
    int best = 71;
    Code best_code = seed;
    std::uniform_real_distribution<double> uniform(0,1);
    for (int restart=0; restart<200; ++restart) {
        Code code = restart % 4 == 0 ? seed : best_code;
        Counts counts{};
        int score=0;
        for (auto &b: code) apply_block(b, 1, counts, score);
        for (int t=0; t<500000; ++t) {
            if (score < best) {
                best = score;
                best_code = code;
                std::cerr << "best " << best << " restart " << restart << " step " << t << '\n';
            }
            if (score == 0) {
                for (auto &b: code) {
                    for (int x: b) std::cout << x << ' ';
                    std::cout << '\n';
                }
                return 0;
            }
            int i=rng()%7, j=1+rng()%4;
            int old=code[i][j], before=score;
            apply_block(code[i], -1, counts, score);
            code[i][j] = rng()%v;
            apply_block(code[i], 1, counts, score);
            double temp = 1.2 * std::pow(0.05, t/500000.0);
            if (score>before && uniform(rng)>std::exp((before-score)/temp)) {
                apply_block(code[i], -1, counts, score);
                code[i][j]=old;
                apply_block(code[i], 1, counts, score);
            }
        }
    }
    std::cerr << "No witness found in bounded search; best score " << best << '\n';
    return 1;
}
