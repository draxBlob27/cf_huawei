// Precedence-constrained maximum-density initial sets give token-cost priorities.
// A source-side minimum cut selects a closed set of agents and their prerequisites.
namespace density {
struct Edge {int v,back;long long cap;};
struct Cut {
    vector<vector<Edge>> adj;vector<int> level,at;
    explicit Cut(int size):adj(size),level(size),at(size){}
    void add(int a,int b,long long cap){
        int i=adj[a].size(),j=adj[b].size();
        adj[a].push_back({b,j,cap});adj[b].push_back({a,i,0});
    }
    bool label(int s,int t){
        fill(level.begin(),level.end(),-1);vector<int> q{s};level[s]=0;
        for(size_t i=0;i<q.size();i++)for(auto &e:adj[q[i]])if(e.cap && level[e.v]<0){
            level[e.v]=level[q[i]]+1;q.push_back(e.v);
        }
        return level[t]>=0;
    }
    long long push(int u,int t,long long cap){
        if(u==t)return cap;
        for(int &i=at[u];i<(int)adj[u].size();i++){
            auto &e=adj[u][i];if(!e.cap||level[e.v]!=level[u]+1)continue;
            auto x=push(e.v,t,min(cap,e.cap));if(x){e.cap-=x;adj[e.v][e.back].cap+=x;return x;}
        }
        return 0;
    }
    void solve(int s,int t){
        while(label(s,t)){fill(at.begin(),at.end(),0);while(push(s,t,LLONG_MAX/4)){}}
    }
};
void split(const vector<int>& jobs,vector<int>& order,double until){
    if(jobs.empty())return;
    if(jobs.size()==1 || elapsed()>=until){order.insert(order.end(),jobs.begin(),jobs.end());return;}
    long long p=0,o=0;for(int u:jobs){p+=P[u];o+=O[u];}
    int m=jobs.size(),source=m,sink=m+1;
    vector<int> idx(n,-1);
    for(int i=0;i<m;i++)idx[jobs[i]]=i;
    Cut cut(m+2);
    for(int i=0;i<m;i++){
        int u=jobs[i];long long profit=P[u]*o-O[u]*p;
        if(profit>0)cut.add(source,i,profit);else if(profit<0)cut.add(i,sink,-profit);
        for(int v:pred[u])if(idx[v]>=0)cut.add(i,idx[v],1LL<<56);
    }
    cut.solve(source,sink);
    vector<int> a,b;
    for(int i=0;i<m;i++)(cut.level[i]<0?b:a).push_back(jobs[i]);
    if(a.empty()||b.empty()){order.insert(order.end(),jobs.begin(),jobs.end());return;}
    split(a,order,until);split(b,order,until);
}
}
void densitySeeds(double until){
    if(n<3||elapsed()>=until)return;
    auto ref=construct(0);if(ref.empty())return;
    vector<int> target;density::split(ref,target,until);
    consider(target);
    for(bool backward:{false,true})for(double mix:{0.,.12,.5}){
        if(elapsed()>=until)return;
        consider(assignment_search::repair(target,backward,mix));
    }
}
