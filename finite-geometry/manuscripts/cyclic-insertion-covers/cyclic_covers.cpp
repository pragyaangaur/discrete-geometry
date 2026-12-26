#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::array<uint64_t,4>;
int power(int q,int n){int r=1;while(n--)r*=q;return r;}

struct Problem {
    int q,n,words,targets;
    std::vector<Mask> balls;
    Mask full{};
    Problem(int q_,int n_):q(q_),n(n_),words(power(q,n)),targets(words*q),balls(words) {
        for(int t=0;t<targets;++t){
            full[t/64]|=uint64_t(1)<<(t%64);
            for(int p=1;p<=words;p*=q){
                int w=t%p+(t/(p*q))*p;
                balls[w][t/64]|=uint64_t(1)<<(t%64);
            }
        }
    }
    bool covers(const std::vector<int>& a)const{
        Mask hit{};
        int w=0;
        for(int i=0;i<n;++i)w=w*q+a[i%a.size()];
        for(size_t j=0;j<a.size();++j){
            for(size_t k=0;k<hit.size();++k)hit[k]|=balls[w][k];
            w=(w%(words/q))*q+a[(j+n)%a.size()];
        }
        return hit==full;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 1;
    int q=std::stoi(argv[1]),n=std::stoi(argv[2]),lo=std::stoi(argv[3]),hi=std::stoi(argv[4]);
    if(q<2 || q>3 || n<1 || n>7 || power(q,n+1)>256 || lo<q*n || hi<lo) {
        std::cerr<<"unsupported search parameters\n";
        return 1;
    }
    Problem p(q,n);
    for(int L=lo;L<=hi;++L){
        std::vector<int>a(L,0);
        uint64_t count=0;
        bool found=false;
        do{
            ++count;
            if(p.covers(a)){found=true;break;}
            int i=L-1;
            while(i>=n&&a[i]==q-1)a[i--]=0;
            if(i<n)break;
            ++a[i];
        }while(true);
        std::cout<<"q="<<q<<" n="<<n<<" L="<<L<<" checked="<<count<<" found="<<found;
        if(found){std::cout<<" word=";for(int x:a)std::cout<<x;}
        std::cout<<std::endl;
        if(found)break;
    }
}
