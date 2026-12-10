// Keep the incumbent's edges as a feasible assignment, and allow alternatives
// within a position-dependent radius. New matching cycles are reconnected and
// projected onto the DAG before rating the complete route.
void arcPatches(const vector<int>& route,double until){
    if(n<5 || int(route.size())!=n || elapsed()>=until)return;
    auto ev=evaluate(route); if(!ev.structural)return;
    const auto &d=construction::instance();
    vector<int> pos(n),parent(n+1),alt;
    for(int k=0;k<n;k++)pos[route[k]]=k;
    parent[n]=route.front();for(int k=0;k<n;k++)parent[route[k]]=k+1<n?route[k+1]:n;
    const double scale=max(1.,ev.gain+Qsum);
    static int round=0;
    for(int it=0;elapsed()<until-.002;it++){
        unsigned pass=round++;
        vector<vector<double>> w(n+1,vector<double>(n+1,1e6));
        double distCost=double(20+rng()%140)/n;
        double changePenalty=double(rng()%38);
        bool local=pass%3!=2;
        for(int u=0;u<n;u++){
            for(int v=0;v<n;v++){
                if(u==v || d.reaches[v][u] || max(d.earliest[u],d.earliest[v]-1)>min(d.latest[u],d.latest[v]-1))continue;
                int delta=abs(pos[u]+1-pos[v]);
                double edge=-S[u][v]+.002*scale*R[u][v];
                w[u][v]=edge+delta*distCost+(parent[u]!=v?changePenalty:0);
                if(local && delta>max(16,n/3))w[u][v]+=90;
            }
            if(d.earliest[u]==0)w[n][u]=distCost*pos[u];
            if(d.latest[u]==n-1)w[u][n]=distCost*(n-1-pos[u]);
        }
        auto cover=assignment_search::cycleCover(w,until);
        if(cover.empty())break;
        vector<int> backward(n+1),changed(n+1);
        for(int u=0;u<=n;u++)backward[parent[u]]=u;
        vector<vector<int>> sets;
        for(int u=0;u<=n;u++)if(!changed[u] && parent[u]!=cover[u]){
            vector<int> cycle;
            for(int v=u;!changed[v];v=backward[cover[v]]){cycle.push_back(v);changed[v]=1;}
            sets.push_back(move(cycle));
        }
        shuffle(sets.begin(),sets.end(),rng);
        for(int t=0;t<6 && elapsed()<until;t++){
            auto next=parent;
            if(t==0)next=cover;
            else if((int)sets.size()<=1)break;
            else {
                int first=rng()%sets.size();
                for(int k=0;k<(int)sets.size();k++)
                    if(k==first || ((t&1) && rng()%4==0))for(int v:sets[k])next[v]=cover[v];
            }
            auto path=assignment_search::joinCycles(next,w,until);
            if(path.empty())break;
            consider(path);
            if(!evaluate(path).structural){
                for(int rev=0;rev<2;rev++){
                    auto repaired=assignment_search::repair(path,rev,0.);
                    if(!repaired.empty())consider(repaired);
                }
            }
        }
    }
}
