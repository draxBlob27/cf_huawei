// Exact subset DP for the overlapping position windows. Non-overlapping
// intervals reuse the same bit; after placing every expiring job, its bit
// is cleared for the next layer.
namespace window_frontier {
using Mask = unsigned long long;
struct Node {
    Mask mask;
    int last, trace;
    long long tokens;
    double value;
};
struct Trace { int prev, vertex; };
struct Layer {
    Mask active = 0, expires = 0;
    vector<int> vertex;
    vector<Mask> needs;
};
struct Layout {
    vector<Layer> layer;
    vector<int> lane;
    bool possible = true;
    Layout() : layer(n), lane(n) {
        const auto& d=construction::instance();
        auto low=d.earliest,high=d.latest;
        // All transitive ancestors need distinct slots before this agent;
        // apply their release dates when computing the earliest completion.
        vector<int> latestOrder(n), earliestOrder(n), topo(n);
        iota(topo.begin(),topo.end(),0); earliestOrder=latestOrder=topo;
        sort(topo.begin(),topo.end(),[&](int i,int j){return low[i]<low[j];});
        for(int round=0;round<2;++round) {
            sort(earliestOrder.begin(),earliestOrder.end(),[&](int i,int j){return low[i]<low[j];});
            sort(latestOrder.begin(),latestOrder.end(),[&](int i,int j){return high[i]>high[j];});
            auto oldLow=low,oldHigh=high;
            for(int v:topo) {
                int start=0,finish=n-1;
                for(int a:earliestOrder) if(d.reaches[a][v]) start=max(start,oldLow[a])+1;
                for(int a:latestOrder) if(d.reaches[v][a]) finish=min(finish,oldHigh[a])-1;
                low[v]=max(low[v],start);
                high[v]=min(high[v],finish);
            }
        }
        sort(topo.begin(),topo.end(),[&](int i,int j){return low[i]<low[j];});
        vector<int> occupiedUntil;
        for(int i:topo){
            int b=0;
            while(b<int(occupiedUntil.size()) && occupiedUntil[b]>=low[i]) ++b;
            // Dense windows give exponentially many states. The separate
            // beam constructor can handle those instances with a fixed width.
            if(b>=42){possible=false;return;}
            if(b==int(occupiedUntil.size()))occupiedUntil.push_back(-1);
            occupiedUntil[b]=high[i]; lane[i]=b;
        }
        const int width=int(occupiedUntil.size());
        for(int k=0;k<n;k++){
            auto &l=layer[k];l.vertex.assign(width,-1);l.needs.assign(width,0);
            for(int v=0;v<n;v++) if(low[v]<=k && k<=high[v]){
                int b=lane[v]; Mask bit=Mask(1)<<b;
                l.active|=bit;l.vertex[b]=v;
                if(high[v]==k)l.expires|=bit;
                for(int p:pred[v]) {
                    if(low[p]>k)l.needs[b]|=bit;
                    else if(high[p]>=k)l.needs[b]|=Mask(1)<<lane[p];
                }
            }
        }
    }
};

bool solve(const Layout &layout,double gainWeight,double riskWeight,double costWeight,
           double until,vector<int>& result){
    vector<Node> current{{0,n,-1,L0,0}};
    vector<Trace> trace;
    for(int pos=0;pos<n;++pos){
        if(elapsed()>=until) return false;
        const auto& layer=layout.layer[pos];
        unordered_map<Mask,int> ids;
        vector<Node> next;
        int reserve=int(min<size_t>(200000,1+2*current.size()));
        ids.reserve(reserve);next.reserve(reserve);
        for(size_t q=0;q<current.size();++q) {
            if((q&1023)==0 && elapsed()>=until) return false;
            const Node &s=current[q];
            Mask expired=layer.expires&~s.mask;
            if(expired&(expired-1))continue;
            Mask options=expired?expired:(layer.active&~s.mask);
            for(;options;options&=options-1){
                int b=__builtin_ctzll(options);
                if(layer.needs[b]&~s.mask)continue;
                int v=layer.vertex[b];
                Mask mask=(s.mask|(Mask(1)<<b))&~layer.expires;
                Mask key=(mask<<9)|v;
                double val=s.value-costWeight*(s.tokens*P[v]);
                if(s.last<n)val+=gainWeight*S[s.last][v]-riskWeight*R[s.last][v];
                auto [it,inserted]=ids.emplace(key,int(next.size()));
                if(inserted) {
                    if(next.size()>=250000 || trace.size()+next.size()>=4000000) return false;
                    next.push_back({mask,v,s.trace,s.tokens+O[v],val});
                } else if(val>next[it->second].value){
                    next[it->second].value=val;
                    next[it->second].trace=s.trace;
                }
            }
        }
        if(next.empty())return false;
        for(auto &s:next){trace.push_back({s.trace,s.last});s.trace=int(trace.size())-1;}
        current.swap(next);
    }
    const auto &best=*max_element(current.begin(),current.end(),[](const auto&a,const auto&b){return a.value<b.value;});
    result.resize(n);
    int p=best.trace;
    for(int i=n-1;i>=0;--i){result[i]=trace[p].vertex;p=trace[p].prev;}
    return true;
}
}

bool frontierImprove(double until) {
    if(n<3 || elapsed()>=until)return false;
    const window_frontier::Layout layout;
    if(!layout.possible)return false;
    if(bestRoute.empty() && cheapRoute.empty())return false;
    vector<int> result;
    if(bestRoute.empty()){
        if(!window_frontier::solve(layout,0,0,1,until,result))return false;
        consider(result);
        if(bestRoute.empty())return false;
    }
    double penalty=1.;
    for (int it=0;it<5 && elapsed()<until;++it) {
        auto best=evaluate(bestRoute);
        double center=Qsum+best.gain;
        if(center<=1e-12)center=1.;
        if(!window_frontier::solve(layout,1./center,.002,penalty/budget,until,result))return false;
        auto v=evaluate(result);
        consider(result);
        // A tangent upper bound for log gain, and (if needed) a Lagrange
        // multiplier for the hard budget. The fixed output charge cancels.
        double ub=log(center)+(Qsum+v.gain-center)/center-.002*v.risk
                  -penalty*(v.cost/double(budget))+(penalty-1.);
        if(ub<=bestValue+2e-13)return true;
        if(v.cost>budget)penalty=1.+(it%2==0?1.:4.)*max(0.01,penalty);
        else if(penalty>1.)penalty=1.+(penalty-1.)*.35;
    }
    return false;
}
