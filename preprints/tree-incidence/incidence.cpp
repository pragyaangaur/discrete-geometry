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
P parents[23];
int need[23][14],tri[35][3],id[7][7][7],ori[7][7][7];
C face[23][8][8][8];
int paths[23][8][7];
// As in Paper 136, sort by incidence signatures and permute each tied block.
// On each order greedily choose step reversals over F_2 at independent triples.
C canonical(C c){int deg[7]={},pair[7][7]={};
    for(int h=0;h<35;h++)if(c[h]){
        for(int i:tri[h]){deg[i]++;for(int j:tri[h])pair[i][j]++;}
    }
    long long sig[7]={};P p{0,1,2,3,4,5,6};
    for(int i=0;i<7;i++){
        int a[7];for(int j=0;j<7;j++)a[j]=pair[i][j]*16+deg[j];
        sort(a,a+7);sig[i]=deg[i];for(int j:a)sig[i]=sig[i]*256+j;
    }
    sort(p.begin(),p.end(),[&](int i,int j){return sig[i]<sig[j]||(sig[i]==sig[j]&&i<j);});
    C best{};best.fill(2);
    int st[7],en[7],g=0;
    for(int i=0,j;i<7;i=j){
        for(j=i+1;j<7&&sig[p[i]]==sig[p[j]];j++);
        if(j>i+1){st[g]=i;en[g++]=j;}
    }
    bool more;
    do{
        C a{};int basis[7]={},b[7]={};
        for(int h=0;h<35;h++){
            auto [i,j,k]=tri[h];int u=p[i],v=p[j],w=p[k];
            int r=c[id[u][v][w]]*ori[u][v][w];
            if(!r)continue;
            int x=(1<<i)|(1<<j)|(1<<k);
            while(x){int m=__builtin_ctz(x);if(!basis[m]){basis[m]=x;b[m]=r;r=1;break;}x^=basis[m];r*=b[m];}
            a[h]=r;
        }
        best=min(a,best);
        more=false;for(int j=0;j<g;j++)if(next_permutation(p.begin()+st[j],p.begin()+en[j])){more=true;break;}
    }while(more);
 return best;
}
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
 map<C,int> targets;ifstream input("targets.txt");string word;int number;
 while(input>>word>>number){C c;for(int j=0;j<35;j++)c[j]=word[j]-'1';targets[c]=number;}
 ofstream links("links.txt");
 vector<array<int,8>> aut[23];
 for(int z=0;z<23;z++){
    array<int,8> a{0,1,2,3,4,5,6,7};
    do{
        bool good=true;
        for(int j=1;j<=7;j++){
            int x=a[j],y=a[parents[z][j-1]];if(x<y)swap(x,y);
            if(parents[z][x-1]!=y){good=false;break;}
        }
        if(good)aut[z].push_back(a);
    }while(next_permutation(a.begin(),a.end()));
 }
 unordered_set<unsigned long long> seen;
 int n;long cases=0,doubled=0;
 assert(targets.size()==21590);
 // Count the labelled preimages of each requested class two ways.
 vector<int> direct(22129),weighted(22129);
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
            cases++;
            C c{};
            for(auto [i,j,k]:T){
                auto&q=face[z][L[i]][L[j]][L[k]];
                for(int h=0;h<35;h++)c[h]+=q[h];
            }
            int maxv=0;
            for(int x:c)maxv=max(maxv,abs(x));
            if(maxv>1){assert(maxv==2);doubled++;continue;}
            auto it=targets.find(canonical(c));if(it==targets.end())continue;
            direct[it->second]++;
            bool leader=true;
            int stabilizer=0;
            for(auto&a:aut[z]){
                unsigned long long e=0;
                for(int x=0;x<8;x++)for(int r=neighbors[x];r;r&=r-1)e|=1ULL<<(8*a[x]+a[__builtin_ctz(r)]);
                if(e==code)stabilizer++;
                if(e<code){leader=false;break;}
            }
            if(!leader)continue;
            assert(stabilizer>0 && aut[z].size()%stabilizer==0);
            weighted[it->second]+=aut[z].size()/stabilizer;
            links<<it->second<<" "<<z<<" "<<n;
            for(auto f:T)for(int v:f)links<<" "<<L[v];
            links<<"\n";
        }
    }while(next_permutation(L.begin(),L.end()));
 }
 assert(seen.size()==275226 && cases==2151249 && doubled==25584);
 assert(direct==weighted);
 for(auto& item:targets)assert(direct[item.second]>0);
 return 0;
}
