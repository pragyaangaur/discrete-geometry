#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>

constexpr int q = 7, N = q*q*q, K = 46;
using Mask = uint64_t;
using Code = std::array<int,K>;
using Signatures = std::array<Mask,N>;
using Neighborhood = std::array<int,3*q-2>;
std::array<Neighborhood,N> neighborhoods;

std::array<int,3> digits(int x) { return {x/(q*q), x/q%q, x%q}; }
int encode(std::array<int,3> x) { return x[0]*q*q + x[1]*q + x[2]; }

struct State {
    Code code;
    std::array<bool,N> used{};
    Signatures sig{};
    std::unordered_map<Mask,int> frequency;
    int cost = 0;
    explicit State(Code initial) : code(initial) {
        frequency.reserve(N*3);
        for (int i=0;i<K;++i) {
            used[code[i]] = true;
            for (int u: neighborhoods[code[i]]) sig[u] |= Mask{1}<<i;
        }
        for (Mask x: sig) add(x);
    }
    void add(Mask x) {
        int &n = frequency[x];
        cost += (x==0 ? 3 : n);
        ++n;
    }
    void remove(Mask x) {
        auto it = frequency.find(x);
        --it->second;
        cost -= (x==0 ? 3 : it->second);
        if (it->second==0) frequency.erase(it);
    }
    void swap(int i,int p) {
        int old=code[i];
        Mask bit=Mask{1}<<i;
        // Toggle the bit at vertices in precisely one of the neighborhoods.
        // Vertices in both neighborhoods are removed and added in sequence,
        // returning to their original masks.
        for (int u: neighborhoods[old]) {
            remove(sig[u]); sig[u] &= ~bit; add(sig[u]);
        }
        for (int u: neighborhoods[p]) {
            remove(sig[u]); sig[u] |= bit; add(sig[u]);
        }
        used[old]=false; used[p]=true; code[i]=p;
    }
};

int main(int argc,char **argv) {
    int restarts = argc>1 ? std::stoi(argv[1]) : 100;
    int iterations = argc>2 ? std::stoi(argv[2]) : 1500000;
    uint64_t seed = argc>3 ? std::stoull(argv[3]) : 20261224;
    for (int v=0;v<N;++v) {
        auto x=digits(v); int j=0; neighborhoods[v][j++]=v;
        for(int d=0;d<3;++d) for(int a=0;a<q;++a) if(a!=x[d]) {
            auto y=x; y[d]=a; neighborhoods[v][j++]=encode(y);
        }
    }
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> uniform(0,1);
    std::array<int,N> candidates{}; std::iota(candidates.begin(),candidates.end(),0);
    std::array<int,47> original{};
    std::array<int,47> digits7 = {6,13,21,35,44,50,105,112,124,131,143,151,160,203,211,225,232,242,253,264,314,326,330,346,355,363,401,410,421,432,446,465,504,516,520,533,545,552,561,600,602,631,653,654,655,662,666};
    for (int i=0;i<47;++i) {
        int w=digits7[i]; original[i]=encode({w/100,w/10%10,w%10});
    }
    Code best_code{};
    int best=100000;
    for (int restart=0;restart<restarts;++restart) {
        Code initial{};
        if (restart==0 || restart%5==0) {
            int omitted = restart==0 ? 44 : rng()%47;
            int off=0;
            for (int i=0;i<47;++i) if (i!=omitted) initial[off++]=original[i];
        } else initial=best_code;
        State s(initial);
        for(int t=0;t<iterations;++t) {
            if(s.cost<best) {
                best=s.cost; best_code=s.code;
                std::cerr << "best " << best << " restart " << restart << " step " << t << '\n';
            }
            if(s.cost==0) {
                std::sort(s.code.begin(),s.code.end());
                for(int c:s.code) {auto d=digits(c); std::cout<<d[0]<<d[1]<<d[2]<<' ';}
                std::cout<<'\n'; return 0;
            }
            int i=rng()%K, p;
            if (t%4 != 0) {
                int bad=-1, start=rng()%N;
                for (int j=0;j<N;++j) {
                    int u=(start+j)%N;
                    auto f=s.frequency.find(s.sig[u]);
                    if (s.sig[u]==0 || f->second>1) { bad=u; break; }
                }
                std::vector<int> moves;
                if (bad>=0 && s.sig[bad]==0) {
                    for(int x: neighborhoods[bad]) if(!s.used[x]) moves.push_back(x);
                } else if(bad>=0) {
                    int other=-1;
                    for(int j=1;j<N;++j) if(s.sig[(bad+j)%N]==s.sig[bad]) {other=(bad+j)%N;break;}
                    if(other>=0) {
                        for(int x: neighborhoods[bad]) if(!s.used[x] && std::find(neighborhoods[other].begin(), neighborhoods[other].end(), x)==neighborhoods[other].end()) moves.push_back(x);
                        for(int x: neighborhoods[other]) if(!s.used[x] && std::find(neighborhoods[bad].begin(), neighborhoods[bad].end(), x)==neighborhoods[bad].end()) moves.push_back(x);
                    }
                }
                if(!moves.empty()) p=moves[rng()%moves.size()];
                else do {p=rng()%N;} while(s.used[p]);
            } else do {p=rng()%N;} while(s.used[p]);
            int before=s.cost, old=s.code[i];
            s.swap(i,p);
            double temp=1.5*std::pow(0.05, double(t)/iterations);
            if(s.cost>before && uniform(rng)>std::exp((before-s.cost)/temp)) s.swap(i,old);
        }
        if((restart+1)%5==0) std::cerr<<"finished "<<restart+1<<" restarts; best "<<best<<'\n';
    }
    std::cerr<<"Bounded search found no zero-cost witness; best "<<best<<'\n';
    return 1;
}
