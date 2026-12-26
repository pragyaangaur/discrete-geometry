#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>

// Resolving sets for the Grassmann graph of binary 2-spaces of F_2^7.
constexpr int N=2667, K=42;
using Line=std::array<int,3>;
using Code=std::array<int,K>;
using Mask=uint64_t;
std::array<Line,N> lines;
std::array<std::vector<int>,N> adj;
std::array<std::array<int,128>,128> lineId;
bool meets(const Line &a,const Line &b) {
    for(int x:a)for(int y:b)if(x==y)return true;
    return false;
}
struct State {
    Code code;
    std::array<bool,N> used{};
    std::array<Mask,N> sig{};
    std::unordered_map<Mask,int> frequency;
    int cost=0;
    explicit State(Code c):code(c) {
        frequency.reserve(N*3);
        for(int i=0;i<K;++i){used[c[i]]=true;for(int u:adj[c[i]])sig[u]|=Mask{1}<<i;}
        for(int i=0;i<N;++i)if(!used[i])add(sig[i]);
    }
    void add(Mask m){int &n=frequency[m];cost+=n;++n;}
    void remove(Mask m){auto it=frequency.find(m);--it->second;cost-=it->second;if(it->second==0)frequency.erase(it);}
    void swap(int i,int p) {
        int old=code[i];Mask b=Mask{1}<<i;
        remove(sig[p]);used[p]=true;
        for(int u:adj[old]){if(!used[u])remove(sig[u]);sig[u]&=~b;if(!used[u])add(sig[u]);}
        for(int u:adj[p]){if(!used[u])remove(sig[u]);sig[u]|=b;if(!used[u])add(sig[u]);}
        used[old]=false;add(sig[old]);code[i]=p;
    }
};
int main(int argc,char**argv) {
    int restarts=argc>1?std::stoi(argv[1]):20, iterations=argc>2?std::stoi(argv[2]):500000;
    uint64_t seed=argc>3?std::stoull(argv[3]):20261231;
    int n=0;
    for(int a=1;a<128;++a)for(int b=a+1;b<128;++b){int c=a^b;if(c>b){lines[n]={a,b,c};lineId[a][b]=lineId[b][a]=lineId[a][c]=lineId[c][a]=lineId[b][c]=lineId[c][b]=n++;}}
    if(n!=N)return 2;
    for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(meets(lines[i],lines[j]))adj[i].push_back(j);
    for(auto &v:adj)if(v.size()!=187)return 3;
    std::array<std::array<int,2>,43> source={{{15,102},{3,33},{35,78},{60,73},{59,76},{17,72},{4,82},{10,18},{20,103},{22,40},{8,69},{1,52},{39,93},{12,19},{6,112},{13,85},{23,75},{27,41},{21,100},{42,69},{30,101},{59,67},{55,74},{25,32},{36,68},{9,68},{51,65},{26,43},{29,45},{11,84},{16,64},{58,81},{61,87},{56,79},{38,71},{28,99},{2,5},{54,94},{47,83},{63,70},{46,90},{14,98},{37,91}}};
    std::array<int,43> orig{};for(int i=0;i<43;++i)orig[i]=lineId[source[i][0]][source[i][1]];
    Code bestCode{};int best=N*N;
    for(int omitted=0;omitted<43;++omitted){Code init{};int off=0;for(int j=0;j<43;++j)if(j!=omitted)init[off++]=orig[j];State s(init);if(s.cost<best){best=s.cost;bestCode=init;}}
    std::cerr<<"best initial deletion cost "<<best<<'\n';
    std::mt19937_64 rng(seed);std::uniform_real_distribution<double> u(0,1);
    for(int restart=0;restart<restarts;++restart){State s(bestCode);
      for(int t=0;t<iterations;++t){
        if(s.cost<best){best=s.cost;bestCode=s.code;std::cerr<<"best "<<best<<" restart "<<restart<<" step "<<t<<'\n';}
        if(s.cost==0){for(int id:s.code)std::cout<<lines[id][0]<<' '<<lines[id][1]<<'\n';return 0;}
        int i=rng()%K,p=-1;
        if(t%4!=0){
          int a=-1,b=-1,start=rng()%N;
          for(int j=0;j<N;++j){int x=(start+j)%N;if(!s.used[x]&&s.frequency.at(s.sig[x])>1){a=x;break;}}
          if(a>=0){for(int j=1;j<N;++j){int x=(a+j)%N;if(!s.used[x]&&s.sig[x]==s.sig[a]){b=x;break;}}
            if(b>=0){std::vector<int> moves;for(int x:adj[a])if(!s.used[x]&&(x==a||!meets(lines[x],lines[b])))moves.push_back(x);
              for(int x:adj[b])if(!s.used[x]&&(x==b||!meets(lines[x],lines[a])))moves.push_back(x);
              if(!moves.empty())p=moves[rng()%moves.size()];
            }
          }
        }
        if(p<0)do{p=rng()%N;}while(s.used[p]);
        int old=s.code[i],before=s.cost;s.swap(i,p);
        double temp=3.5*std::pow(0.025,double(t)/iterations);
        if(s.cost>before&&u(rng)>std::exp((before-s.cost)/temp))s.swap(i,old);
      }
      std::cerr<<"finished restart "<<restart+1<<", best "<<best<<'\n';
    }
    std::cerr<<"No zero-cost witness in bounded search; best "<<best<<'\n';return 1;
}
