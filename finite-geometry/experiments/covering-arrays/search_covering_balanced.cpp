#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

// A balanced array from 26 complemented pairs of binary 8-bit rows.
constexpr int R=128, K=26, M=56*16;
std::array<std::array<int,56>,R> cover;
using Code=std::array<int,K>;
struct State {
    Code code;
    std::array<bool,R> used{};
    std::array<int,M> frequency{};
    int cost=M;
    explicit State(Code c):code(c) {
        for(int r:c) {used[r]=true; add(r);}
    }
    void add(int r) {for(int j:cover[r]) if(frequency[j]++==0) --cost;}
    void remove(int r) {for(int j:cover[r]) if(--frequency[j]==0) ++cost;}
    void swap(int i,int p) {int r=code[i];remove(r);add(p);used[r]=false;used[p]=true;code[i]=p;}
};
int main() {
    int m=0;
    for(int mask=0;mask<256;++mask) if(__builtin_popcount((unsigned)mask)==5) {
        for(int r=0;r<R;++r) {
            int p=0,k=0;
            for(int i=0;i<8;++i) if((mask>>i)&1) p|=((r>>i)&1)<<k++;
            cover[r][m]=m*16+std::min(p,31^p);
        }
        ++m;
    }
    std::mt19937_64 rng(20261230);std::uniform_real_distribution<double> u(0,1);
    std::array<int,R> pool{};std::iota(pool.begin(),pool.end(),0);
    Code bestCode{};int best=M;
    for(int restart=0;restart<100;++restart) {
        Code init;
        if(restart%5==0) {std::shuffle(pool.begin(),pool.end(),rng);std::copy_n(pool.begin(),K,init.begin());}
        else init=bestCode;
        State s(init);
        for(int t=0;t<1000000;++t) {
            if(s.cost<best) {best=s.cost;bestCode=s.code;std::cerr<<"best "<<best<<" restart "<<restart<<" step "<<t<<'\n';}
            if(s.cost==0) {std::vector<int> rows;for(int r:s.code){rows.push_back(r);rows.push_back(r^255);}std::sort(rows.begin(),rows.end());for(int r:rows)std::cout<<r<<' ';std::cout<<'\n';return 0;}
            int i=rng()%K,p;
            if(t%3!=0) {
                int miss=rng()%M;
                while(s.frequency[miss]!=0) miss=(miss+1)%M;
                std::vector<int> moves;
                for(int r=0;r<R;++r) if(!s.used[r] && cover[r][miss/16]==miss) moves.push_back(r);
                if(!moves.empty()) p=moves[rng()%moves.size()];else do{p=rng()%R;}while(s.used[p]);
            } else do{p=rng()%R;}while(s.used[p]);
            int before=s.cost,old=s.code[i];s.swap(i,p);
            double temp=2.5*std::pow(0.025,t/1000000.0);
            if(s.cost>before && u(rng)>std::exp((before-s.cost)/temp))s.swap(i,old);
        }
        if((restart+1)%5==0)std::cerr<<"finished "<<restart+1<<" restarts; best "<<best<<'\n';
    }
    std::cerr<<"No zero-cost witness in bounded search; best "<<best<<'\n';
    return 1;
}
