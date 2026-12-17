#define main oldmain
#include "enum.cpp"
#undef main
int main(){
 int m=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
    tri[m][0]=i;tri[m][1]=j;tri[m][2]=k;
    F t{i,j,k};do{int a=t[0],b=t[1],c=t[2];id[a][b][c]=m;ori[a][b][c]=((a>b)+(b>c)+(a>c))%2?-1:1;}while(next_permutation(t.begin(),t.end()));m++;
 }
 unordered_set<C,Hash> classes;string s;ifstream in("forms.txt");ofstream out("classes.txt");
 while(in>>s){
    C c;int deg[7]={},pair[7][7]={};
    for(int h=0;h<35;h++)if((c[h]=s[h]-'1')){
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
    if(classes.insert(best).second){for(int v:best)out<<char('1'+v);out<<"\n";}
 }
 cout<<classes.size()<<" classes\n";
}
