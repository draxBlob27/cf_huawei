// An ideal of a partially ordered set intersects each chain in a prefix.
// This representation can be much smaller than the set of jobs whose legal
// windows overlap. At a fixed ideal, emitted tokens are independent of order.
namespace chain_exact {
constexpr int K=10;
struct Layout{
    vector<vector<int>> chains;
    vector<array<unsigned short,K>> needs;
    vector<int> owner,index;
    vector<vector<int>> due;
    array<uint64_t,K> stride{};
    bool ready=false;
    explicit Layout(const vector<int>& order):needs(n),owner(n),index(n){
        if(order.empty())return;
        vector<int> depth(n),levels(n);
        for(int v:order){
            for(int u:pred[v])depth[v]=max(depth[v],depth[u]+1);
            if(++levels[depth[v]]>K)return;
        }
        const auto& d=construction::instance();
        vector<int> left(n,-1),right(n,-1),distance(n);
        // A matching in the transitive DAG gives a minimum chain partition.
        for(;;){
            vector<int> bfs;fill(distance.begin(),distance.end(),-1);
            for(int v:order)if(left[v]<0){distance[v]=0;bfs.push_back(v);}
            for(size_t j=0;j<bfs.size();j++){
                int u=bfs[j];
                for(int v:order)if(d.reaches[u][v] && right[v]>=0 && distance[right[v]]<0){
                    distance[right[v]]=distance[u]+1;bfs.push_back(right[v]);
                }
            }
            auto augment=[&](auto&& self,int u)->bool{
                for(int v:order)if(d.reaches[u][v]){
                    int p=right[v];
                    if(p<0 || (distance[p]==distance[u]+1 && self(self,p))){left[u]=v;right[v]=u;return true;}
                }
                distance[u]=-1;return false;
            };
            int changed=0;
            for(int u:order)if(left[u]<0 && augment(augment,u))++changed;
            if(!changed)break;
        }
        for(int u:order)if(right[u]<0){
            int c=chains.size();if(c==K)return;
            chains.emplace_back();
            for(int v=u;v!=-1;v=left[v]){owner[v]=c;index[v]=chains[c].size();chains[c].push_back(v);}
        }
        uint64_t prod=1;
        for(int c=0;c<(int)chains.size();c++){
            uint64_t radix=chains[c].size()+1;
            if(prod>UINT64_MAX/radix)return;
            stride[c]=prod;prod*=radix;
        }
        due.assign(chains.size(),vector<int>(n));
        for(int v=0;v<n;v++){
            for(int u:pred[v])needs[v][owner[u]]=max<int>(needs[v][owner[u]],index[u]+1);
            auto& row=due[owner[v]];row[hi[v]]=max(row[hi[v]],index[v]+1);
        }
        for(auto& row:due)for(int i=1;i<n;i++)row[i]=max(row[i],row[i-1]);
        ready=true;
    }
};
struct State{
    uint64_t key=0;
    array<unsigned short,K> count{};
    array<double,K> score;
    array<int,K> trace;
    long long out=0;
    State(){score.fill(-1e70);}
};
struct Link{int prev,job;};
bool solve(const Layout& data,double gain,double risk,double price,double until,vector<int>& path){
    int k=data.chains.size();
    vector<State> cur(1),next;
    vector<Link> links;
    unordered_map<uint64_t,int> lookup;
    vector<double> w(n*n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)w[i*n+j]=gain*S[i][j]-risk*R[i][j];
    for(int t=0;t<n;t++){
        if(elapsed()>=until)return false;
        next.clear();lookup.clear();
        for(int q=0;q<(int)cur.size();q++){
            auto& a=cur[q];
            if((q&511)==0 && (elapsed()>=until || links.size()>2200000))return false;
            int urgent=-1;
            for(int c=0;c<k;c++)if(a.count[c]<data.due[c][t]){
                if(urgent!=-1 || a.count[c]+1<data.due[c][t]){urgent=-2;break;}
                urgent=c;
            }
            if(urgent==-2)continue;
            for(int c=0;c<k;c++){
                if((urgent>=0 && c!=urgent)||a.count[c]==data.chains[c].size())continue;
                int v=data.chains[c][a.count[c]];if(t<lo[v] || t>hi[v])continue;
                bool ok=true;for(int j=0;j<k;j++)if(a.count[j]<data.needs[v][j]){ok=false;break;}
                if(!ok)continue;
                double top=t?-1e70:0;int prev=-1;
                for(int j=0;j<k;j++)if(a.score[j]>-1e60){
                    int u=data.chains[j][a.count[j]-1];double val=a.score[j]+w[u*n+v];
                    if(val>top){top=val;prev=a.trace[j];}
                }
                auto id=a.key+data.stride[c];
                auto [it,added]=lookup.emplace(id,next.size());
                if(added){
                    if(next.size()>85000)return false;
                    next.emplace_back();auto& b=next.back();b.key=id;b.count=a.count;++b.count[c];b.out=a.out+O[v];
                }
                // Destination counts and terminal chain uniquely identify the
                // source ideal, so no other transition writes this cell.
                auto& b=next[it->second];b.score[c]=top-price*a.out*P[v];
                b.trace[c]=links.size();links.push_back({prev,v});
            }
        }
        if(next.empty())return false;cur.swap(next);
    }
    auto& end=cur.front();int j=max_element(end.score.begin(),end.score.begin()+k)-end.score.begin();
    path.resize(n);int link=end.trace[j];
    for(int t=n;t-->0;){path[t]=links[link].job;link=links[link].prev;}
    return true;
}
}
bool exactChains(double until){
    if(cheapRoute.empty() || elapsed()>=until)return false;
    chain_exact::Layout d(cheapRoute);if(!d.ready)return false;
    vector<int> route;
    if(bestRoute.empty()){
        if(!chain_exact::solve(d,0,0,1.,until,route))return false;
        consider(route);if(bestRoute.empty())return false;
    }
    double low=1.,high=0.,mult=1.;
    for(int it=0;it<7 && elapsed()<until;it++){
        auto e=evaluate(bestRoute);double center=max(1e-12,Qsum+e.gain);
        if(!chain_exact::solve(d,1./center,.002,mult/double(budget),until,route))return false;
        auto v=evaluate(route);if(!v.structural)return false;
        consider(route);
        double upper=log(center)+(Qsum+v.gain-center)/center-.002*v.risk
            -mult*(v.cost/double(budget))+(mult-1.);
        if(upper<=bestValue+2e-12)return true;
        if(v.cost>budget){
            low=mult;mult=high?(low+high)*.5:mult*2.;
        }else if(mult>1.){high=mult;mult=.5*(low+high);}
    }
    return false;
}
