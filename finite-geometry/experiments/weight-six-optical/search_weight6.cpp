#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
#include <algorithm>

// Weight-six difference packings at the unresolved lengths in Baicheva and Topalova (2026).
constexpr int weight=6, blocks=4;
using Block=std::array<int,weight>;
using Code=std::array<Block,blocks>;
int distance(int a,int b,int v){int d=std::abs(a-b);return std::min(d,v-d);}
int penalty(int d,int n,int v){if(d==0||(v%2==0&&d==v/2))return n;return std::max(0,n-1);}
void apply(const Block &b,int sign,std::vector<int>&counts,int &score,int v){
    for(int i=0;i<weight;++i)for(int j=i+1;j<weight;++j){int d=distance(b[i],b[j],v);score-=penalty(d,counts[d],v);counts[d]+=sign;score+=penalty(d,counts[d],v);}
}
int main(int argc,char**argv){
    int v=std::stoi(argv[1]);int restarts=argc>2?std::stoi(argv[2]):50;int steps=argc>3?std::stoi(argv[3]):1000000;uint64_t seed=argc>4?std::stoull(argv[4]):20261231;
    std::mt19937_64 rng(seed);std::uniform_real_distribution<double> u(0,1);
    // Published 125 and 127 witnesses, Appendix Table A2 of Baicheva–Topalova.
    const Code base125={{{0,1,3,19,31,54},{0,5,47,64,93,104},{0,7,41,50,77,110},{0,4,67,80,105,119}}};
    const Code base127={{{0,1,3,8,51,113},{0,6,38,61,96,108},{0,4,20,33,60,101},{0,10,34,52,88,116}}};
    Code bestCode=base125;int best=1000;
    for(int restart=0;restart<restarts;++restart){
        Code code=restart%4==0?base125:restart%4==1?base127:bestCode;
        std::vector<int> counts(v/2+1);int score=0;
        for(auto &b:code)apply(b,1,counts,score,v);
        for(int t=0;t<steps;++t){
            if(score<best){best=score;bestCode=code;std::cerr<<"best "<<best<<" restart "<<restart<<" step "<<t<<'\n';}
            if(score==0){for(auto &b:code){for(int x:b)std::cout<<x<<' ';std::cout<<'\n';}return 0;}
            int i=rng()%blocks,j=1+rng()%(weight-1),old=code[i][j],before=score;
            apply(code[i],-1,counts,score,v);code[i][j]=rng()%v;apply(code[i],1,counts,score,v);
            double temp=1.7*std::pow(.025,double(t)/steps);
            if(score>before&&u(rng)>std::exp((before-score)/temp)){apply(code[i],-1,counts,score,v);code[i][j]=old;apply(code[i],1,counts,score,v);}
        }
        if((restart+1)%5==0)std::cerr<<"finished "<<restart+1<<" restarts; best "<<best<<'\n';
    }
    std::cerr<<"No zero-cost witness in bounded search; best "<<best<<'\n';return 1;
}
