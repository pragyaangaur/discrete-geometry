#include <algorithm>
#include <iostream>
#include <fstream>
#include <array>
#include <vector>
#include <map>
using namespace std;
using L=long long;
struct Test {int right,c[35];L t;int q[7];vector<array<int,4>> a[7];};
L f(int i){return L(1)<<(5*i);}
int k[7][7],a[7];
int pf(int r){
 if(!r)return 1;
 int x=__builtin_ctz(r),s=1,y=0;
 r&=r-1;
 for(int b=r;b;b&=b-1){int j=__builtin_ctz(b);
 y+=s*k[x][j]*pf(r^(1<<j));s=-s;}
 return y;
}
int main(){
 ifstream inp("all.txt"),in("classes.txt");ofstream out("squares.txt");
 int n;inp>>n;vector<Test> tests(n);
 L all=0;for(int i=0;i<7;i++)all+=f(i);
 for(auto&t:tests){
    inp>>t.t>>t.right;for(auto&x:t.c)inp>>x;
    for(int i=0;i<7;i++){
        t.q[i]=(t.t==all+2*f(i));
        for(int s=0;s<128;s++)if(!(s>>i&1)&&__builtin_popcount(s)==4){
            L r=t.t-2*f(i);array<int,4> v{};int m=0;
            for(int b=s;b;b&=b-1){int j=__builtin_ctz(b);r-=f(j);v[m++]=j;}
            bool ok=r>=0;int w=0;
            for(int b=0;b<7;b++){int u=(r>>(5*b))&31;if(u>1)ok=false;w+=u;}
            if(ok&&w==3)t.a[i].push_back(v);
        }
    }
 }
 map<L,int> ids;
 for(int i=0;i<n;i++)ids[tests[i].t]=i;
 vector<vector<array<int,2>>> moves(n);
 for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=a;c<7;c++)for(int d=b;d<7;d++){
    L v=f(a)+f(c)-f(b)-f(d);
    if(v<=0 || (a==b&&a!=0))continue;
    for(int i=0;i<n;i++){
        L t=tests[i].t;
        if(ids.count(t+v)&&ids.count(t-v))moves[i].push_back({ids[t-v],ids[t+v]});
    }
 }
 int c[7][7][7]={},loc[35][3],j=0;
 for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int d=b+1;d<7;d++){
    loc[j][0]=a;loc[j][1]=b;loc[j][2]=d;j++;
 }
 string s;map<int,int> stats;
 while(in>>s){

    for(int m=0;m<35;m++){
        auto [a,b,d]=loc[m];int v=s[m]-'1';
        c[a][b][d]=c[b][d][a]=c[d][a][b]=v;
        c[a][d][b]=c[b][a][d]=c[d][b][a]=-v;
    }
    int h[7];
    for(int i=0;i<7;i++){
        for(int j=0;j<7;j++)for(int l=0;l<7;l++)k[j][l]=c[i][j][l];
        int z=pf(127^(1<<i));h[i]=z*z;
    }
    vector<int> base(n);
    vector<int> neg;
    for(int l=0;l<n;l++){
        auto&t=tests[l];
        int u=-t.right;
        for(int m=0;m<35;m++)if(s[m]=='1')u+=t.c[m];
        base[l]=u;
        if(u<0||any_of(t.q,t.q+7,[](int v){return v;}))neg.push_back(l);
    }
    if(*min_element(base.begin(),base.end())>=0){
        out<<"7 0\n";stats[7]++;continue;
    }
    bool done=false;
    for(int i=0;i<7&&!done;i++){
        vector<int> memo(n,-999999);
        auto get=[&](int l)->int&{
            if(memo[l]!=-999999)return memo[l];
            auto&t=tests[l];int z=base[l]-7*t.q[i]*h[i];
            auto&v=c[i];
            for(auto [a,b,d,e]:t.a[i]){
                int x=v[a][b]*v[d][e]-v[a][d]*v[b][e]+v[a][e]*v[b][d];
                z+=6*x*x;
            }
            memo[l]=z*2;return memo[l];
        };
        vector<array<int,3>> sol;
        bool ok=true;
        for(int l:neg){
            int&z=get(l);
            if(z>=0)continue;
            for(auto [a,b]:moves[l]){
                int k=min({-z/2,get(a),get(b)});
                if(k<=0)continue;
                z+=2*k;get(a)-=k;get(b)-=k;sol.push_back({a,b,k});
                if(z==0)break;
            }
            if(z<0){ok=false;break;}
        }
        if(ok){
            out<<i<<" "<<sol.size();
            for(auto [a,b,k]:sol)out<<" "<<tests[a].t<<" "<<tests[b].t<<" "<<k;
            out<<"\n";stats[i]++;done=true;
        }
    }
    if(!done){out<<"-1 0\n";stats[-1]++;}
 }
 for(auto [k,v]:stats)cout<<k<<":"<<v<<" ";cout<<"\n";
}
