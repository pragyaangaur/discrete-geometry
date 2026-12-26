#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>

// Exact depth-first enumeration of 0-containing sets with every positive
// difference occurring at most twice. For a fixed bound M, candidates are
// taken in increasing order and a branch is pruned only on a third occurrence.
struct Search {
    int k,M;
    std::vector<int> count,path;
    uint64_t nodes=0;
    Search(int k,int M):k(k),M(M),count(M+1),path{0}{}
    bool visit(){
        ++nodes;
        int m=path.size();
        if(m==k)return true;
        for(int x=path.back()+1;x<=M-(k-m-1);++x){
            bool valid=true;
            for(int y:path)if(count[x-y]>=2){valid=false;break;}
            if(!valid)continue;
            for(int y:path)++count[x-y];
            path.push_back(x);
            if(visit())return true;
            path.pop_back();
            for(int y:path)--count[x-y];
        }
        return false;
    }
};
int main(int argc,char**argv){
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    for(int k=lo;k<=hi;++k){
        for(int M=(k*(k-1)+3)/4;;++M){
            Search s(k,M);bool found=s.visit();std::cout<<k<<' '<<M<<' '<<s.nodes<<' '<<(found?"YES":"NO");
            if(found)for(int x:s.path)std::cout<<' '<<x;
            std::cout<<std::endl;if(found)break;
        }
    }
}
