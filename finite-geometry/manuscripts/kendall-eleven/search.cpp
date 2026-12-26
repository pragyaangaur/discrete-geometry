#define main heuristic_main
#include "kendall.cpp"
#undef main
vector<int> best,cl; uint64_t nodes=0; int target;
void record(){if(cl.size()<=best.size())return;best=cl;cerr<<"best "<<best.size()<<" nodes "<<nodes<<endl;cout<<"size "<<best.size()<<endl;for(int i:best){for(int j:perms[i])cout<<j;cout<<'\n';}cout<<flush;if((int)best.size()==target)exit(0);}
void expand(Mask P){nodes++;if(nodes%1000000==0)cerr<<"nodes "<<nodes<<endl;if(!P.any()){record();return;}vector<int> v,col;int c=0;Mask rem=P;while(rem.any()){c++;Mask avail=rem;for(int j=0;j<N;j++)if(avail[j]){v.push_back(j);col.push_back(c);rem.reset(j);avail.reset(j);avail&=~adj[j];}}for(int i=(int)v.size()-1;i>=0;i--){if((int)cl.size()+col[i]<= (int)best.size())return;int j=v[i];cl.push_back(j);expand(P&adj[j]);cl.pop_back();P.reset(j);}}
int main(int argc,char**argv){int d=argc>1?atoi(argv[1]):11;target=argc>2?atoi(argv[2]):10;init(d);cl={0};best.resize(8);expand(adj[0]);cerr<<"complete "<<best.size()<<" nodes "<<nodes<<endl;}
