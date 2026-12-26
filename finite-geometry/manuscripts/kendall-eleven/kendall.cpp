#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int N=5040;
using Mask=bitset<N>;
vector<array<int,7>> perms; vector<unsigned> bits; Mask adj[N];
mt19937_64 rng(20261225);
void init(int d){array<int,7> p{1,2,3,4,5,6,7};do{perms.push_back(p);int pos[8];for(int i=0;i<7;i++)pos[p[i]]=i;unsigned x=0;int t=0;for(int i=1;i<=7;i++)for(int j=i+1;j<=7;j++)if(pos[i]>pos[j])x|=1u<<t++;else t++;bits.push_back(x);}while(next_permutation(p.begin(),p.end()));for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(__builtin_popcount(bits[i]^bits[j])>=d){adj[i].set(j);adj[j].set(i);}}
int main(int argc,char**argv){int d=argc>1?atoi(argv[1]):11,rest=argc>2?atoi(argv[2]):100000;init(d);vector<int> best;for(int r=0;r<rest;r++){
 vector<int> cl{0};Mask cand=adj[0];if(!best.empty()&&r%3==0){for(int i:best)if(i&&rng()%3){cl.push_back(i);cand&=adj[i];}}
 while(cand.any()){vector<int> v;for(int i=0;i<N;i++)if(cand[i])v.push_back(i);int pick=v[rng()%v.size()],val=-1;for(int z=0;z<min<int>(20,v.size());z++){int j=v[rng()%v.size()],s=(cand&adj[j]).count();if(s>val){val=s;pick=j;}}cl.push_back(pick);cand&=adj[pick];}
 if(cl.size()>best.size()){best=cl;cerr<<"best "<<best.size()<<" restart "<<r<<endl;cout<<"size "<<best.size()<<endl;for(int i:best){for(int v:perms[i])cout<<v;cout<<'\n';}cout<<flush;}}
return 0;
}
