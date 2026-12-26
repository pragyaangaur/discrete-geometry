#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr size_t N=2520;
using Word=array<int,7>;
using Set=bitset<N>;
vector<Word> words;
Set adjacency[N];
uint64_t nodes=0;
int distance(const Word &a,const Word &b){int pos[7];for(int i=0;i<7;i++)pos[b[i]]=i;int d=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)d+=pos[a[i]]>pos[a[j]];return d;}
bool exists(Set p,int need){++nodes;if(need==0)return true;if(p.count()<size_t(need))return false;
 // Partition into independent classes. The final remaining class order is independent of the discovery search.
 vector<int> order,classes;int color=0;Set todo=p;
 while(todo.any()){color++;Set independent=todo;for(int j=N-1;j>=0;j--)if(independent[j]){order.push_back(j);classes.push_back(color);todo.reset(j);independent.reset(j);independent&=~adjacency[j];}}
 for(int k=(int)order.size()-1;k>=0;k--){if(classes[k]<need)return false;int v=order[k];p.reset(v);if(exists(p&adjacency[v],need-1))return true;}return false;
}
int main(){Word id{0,1,2,3,4,5,6},p=id;do{if(distance(id,p)>=11)words.push_back(p);}while(next_permutation(p.begin(),p.end()));if(words.size()!=N)return 2;
 vector<int> degree(N);for(size_t i=0;i<N;i++)for(size_t j=i+1;j<N;j++)if(distance(words[i],words[j])>=11){degree[i]++;degree[j]++;}
 vector<int> perm(N);for(size_t i=0;i<N;i++)perm[i]=i;stable_sort(perm.begin(),perm.end(),[&](int a,int b){return degree[a]<degree[b];});auto copy=words;for(size_t i=0;i<N;i++)words[i]=copy[perm[i]];
 for(size_t i=0;i<N;i++)for(size_t j=i+1;j<N;j++)if(distance(words[i],words[j])>=11){adjacency[i].set(j);adjacency[j].set(i);}
 Set all;all.set();bool result=exists(all,8);cout<<"candidate vertices "<<words.size()<<", nodes "<<nodes<<", 8-clique exists "<<result<<endl;return result?1:0;}
