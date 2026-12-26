#include <algorithm>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>

int del(int t,int i){return (t&((1<<i)-1))|((t>>(i+1))<<i);}
int main(int argc,char**argv){
    int n=std::stoi(argv[1]),K=std::stoi(argv[2]);uint64_t seed=argc>3?std::stoull(argv[3]):20261231;
    int N=1<<n,T=N*2;
    std::vector<std::vector<int>> targets(N),deletions(T);
    for(int t=0;t<T;++t){std::set<int> ds;for(int j=0;j<=n;++j)ds.insert(del(t,j));for(int x:ds){deletions[t].push_back(x);targets[x].push_back(t);}}
    std::mt19937_64 rng(seed);std::uniform_real_distribution<double> u(0,1);
    std::vector<int> pool(N);std::iota(pool.begin(),pool.end(),0);
    std::vector<int> bestCode;int best=T;
    for(int restart=0;restart<100;++restart){
        std::vector<int> code;
        if(restart%5==0){std::shuffle(pool.begin(),pool.end(),rng);code.assign(pool.begin(),pool.begin()+K);}else code=bestCode;
        std::vector<bool> used(N);std::vector<int> freq(T);int cost=T;
        auto add=[&](int x){used[x]=true;for(int t:targets[x])if(freq[t]++==0)--cost;};
        auto remove=[&](int x){used[x]=false;for(int t:targets[x])if(--freq[t]==0)++cost;};
        for(int x:code)add(x);
        for(int s=0;s<500000;++s){
            if(cost<best){best=cost;bestCode=code;std::cerr<<"best "<<best<<" restart "<<restart<<" step "<<s<<'\n';}
            if(cost==0){std::sort(code.begin(),code.end());for(int x:code)std::cout<<x<<' ';std::cout<<'\n';return 0;}
            int i=rng()%K,p=-1;
            if(s%4!=0){int t=rng()%T;while(freq[t])t=(t+1)%T;p=deletions[t][rng()%deletions[t].size()];}
            else do{p=rng()%N;}while(used[p]);
            int old=code[i],before=cost;remove(old);add(p);code[i]=p;
            double temp=1.7*std::pow(.03,s/500000.0);
            if(cost>before&&u(rng)>std::exp((before-cost)/temp)){remove(p);add(old);code[i]=old;}
        }
    }
    std::cerr<<"bounded search failed, best "<<best<<'\n';return 1;
}
