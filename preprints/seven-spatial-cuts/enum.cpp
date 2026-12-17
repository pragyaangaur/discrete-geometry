#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
#include <map>
using namespace std;
using P=array<int,7>;
using F=array<int,3>;
using C=array<signed char,35>;
using Key=array<unsigned char,35>;
struct Hash{size_t operator()(const C& a)const{size_t x=0;for(auto y:a)x=x*1331+(y+3);return x;}};
P parents[23];
int need[23][14],tri[35][3],id[7][7][7],ori[7][7][7];
C face[23][8][8][8];
int paths[23][8][7];
int main(){
 ifstream in("inputs.txt");
 int m=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
    tri[m][0]=i;tri[m][1]=j;tri[m][2]=k;
    F t{i,j,k};do{int a=t[0],b=t[1],c=t[2];id[a][b][c]=m;ori[a][b][c]=((a>b)+(b>c)+(a>c))%2?-1:1;}while(next_permutation(t.begin(),t.end()));m++;
 }
 for(int z=0;z<23;z++){
    auto&p=parents[z];for(int&i:p)in>>i;
    int S[8];for(int i=0;i<8;i++)S[i]=1<<i;
    for(int i=6;i>=0;i--){S[p[i]]|=S[i+1];need[z][i]=S[i+1];need[z][i+7]=255^S[i+1];}
    for(int i=0;i<8;i++)for(int j=0;j<7;j++)paths[z][i][j]=(S[j+1]>>i)&1;
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)for(int c=0;c<8;c++){
        auto u=paths[z][a],v=paths[z][b],w=paths[z][c];
        for(int t=0;t<35;t++){
            auto [i,j,k]=tri[t];
            face[z][a][b][c][t]=u[i]*(v[j]*w[k]-v[k]*w[j])+u[j]*(v[k]*w[i]-v[i]*w[k])+u[k]*(v[i]*w[j]-v[j]*w[i]);
        }
    }
 }
 unordered_set<unsigned long long> seen;
 unordered_set<C,Hash> distinct;
 ofstream doubles("bad.txt"),forms("forms.txt");
 int count[23]={},bad[23]={},sizes[36]={},n;long cases=0;
 while(in>>n){
    vector<F> T(n);for(auto&f:T)for(int&v:f)in>>v;
    array<int,8> L{0,1,2,3,4,5,6,7};
    do{
        unsigned long long code=0;int neighbors[8]={},vs=0;
        for(auto f:T)for(int k=0;k<3;k++){
            int a=L[f[k]],b=L[f[(k+1)%3]];
            code|=1ULL<<(8*a+b);neighbors[a]|=1<<b;vs|=1<<a;
        }
        if(!seen.insert(code).second)continue;
        bool conn[256]={};
        for(int x=1;x<=255;x++){
            int y=x&vs;if(!y)continue;
            int t=y&-y,r=t;
            while(r){int i=__builtin_ctz(r);r&=r-1;int b=neighbors[i]&y&~t;t|=b;r|=b;}
            conn[x]=t==y;
        }
        for(int z=0;z<23;z++){
            bool ok=true;for(int x:need[z])if(!conn[x]){ok=false;break;}
            if(!ok)continue;
            for(int i=0;i<8;i++)if(!(vs>>i&1)){int rank=(i>0)+std::count(parents[z].begin(),parents[z].end(),i);if(rank<3)ok=false;}
            if(!ok)continue;
            cases++;count[z]++;
            C c{};
            for(auto [i,j,k]:T){
                auto&q=face[z][L[i]][L[j]][L[k]];
                for(int h=0;h<35;h++)c[h]+=q[h];
            }
            int w=0,maxv=0;
            for(int x:c){w+=(x!=0);maxv=max(maxv,abs(x));}
            if(maxv>1){
                assert(maxv==2);
                bad[z]++;
                doubles<<z<<" "<<n;
                for(auto f:T)for(int v:f)doubles<<" "<<L[v];
                doubles<<"\n";continue;
            }
            sizes[w]++;
            int basis[8]={},s[8]={};
            for(int h=0;h<35;h++)if(c[h]){
                auto [i,j,k]=tri[h];int x=(1<<i)|(1<<j)|(1<<k);
                while(x){
                    int b=__builtin_ctz(x);
                    if(!basis[b]){basis[b]=x;s[b]=c[h];c[h]=1;break;}
                    x^=basis[b];c[h]*=s[b];
                }
            }
            if(distinct.insert(c).second){for(int v:c)forms<<char('1'+v);forms<<"\n";}
        }
    }while(next_permutation(L.begin(),L.end()));
 }
 cout<<seen.size()<<" spheres, "<<cases<<" cases, "<<distinct.size()<<" distinct by signs\n";
 for(int z=0;z<23;z++)cout<<z<<" "<<count[z]<<" "<<bad[z]<<"\n";
 for(int i=0;i<=35;i++)if(sizes[i])cout<<i<<":"<<sizes[i]<<" ";cout<<"\n";
 return 0;
}
