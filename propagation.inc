// Test whether an agent can finish by a proposed slot. Every transitive
// prerequisite also acquires a deadline from its longest path to the agent.
// Earliest-free-slot matching checks these deadlines together with all other
// release times and deadlines. Reverse time gives the matching latest bound.
void tightenBounds(double until){
    vector<int> topo,deg(n);
    for(int i=0;i<n;i++){deg[i]=pred[i].size();if(!deg[i])topo.push_back(i);}
    for(size_t i=0;i<topo.size();i++)for(int j:succ[topo[i]])if(!--deg[j])topo.push_back(j);
    if((int)topo.size()!=n)return;
    vector<unsigned short> dist(n*n);
    for(int k=n-1;k>=0;k--){
        int u=topo[k];auto* d=dist.data()+u*n;
        for(int v:succ[u]){
            d[v]=max<unsigned short>(d[v],1);
            auto* from=dist.data()+v*n;
            for(int j=0;j<n;j++)if(from[j])d[j]=max<int>(d[j],1+from[j]);
        }
    }
    vector<int> starts(n),ends(n),head(n),next(n),free(n+1),order(n),lower(n),upper(n);
    for(int sweep=0;sweep<3 && elapsed()<until;sweep++){
        int changed=0;
        for(int backwards=0;backwards<2;backwards++){
            for(int u=0;u<n;u++){
                starts[u]=backwards?n-1-hi[u]:lo[u];
                ends[u]=backwards?n-1-lo[u]:hi[u];
                order[u]=backwards?topo[n-1-u]:topo[u];
            }
            for(int v:order){
                if(elapsed()>=until)return;
                int left=starts[v],right=ends[v];
                int must=0;
                for(int u=0;u<n;u++){
                    int d=backwards?dist[v*n+u]:dist[u*n+v];
                    if(d){left=max(left,starts[u]+d);++must;}
                }
                left=max(left,must);if(left>right)return;
                auto can=[&](int t){
                    fill(head.begin(),head.end(),-1);
                    for(int u=0;u<n;u++){
                        int d=backwards?dist[v*n+u]:dist[u*n+v];
                        int lim=u==v?t:(d?min(ends[u],t-d):ends[u]);
                        if(lim<starts[u])return false;
                        next[u]=head[lim];head[lim]=u;
                    }
                    iota(free.begin(),free.end(),0);
                    auto available=[&](int k){while(k!=free[k]){free[k]=free[free[k]];k=free[k];}return k;};
                    for(int t=0;t<n;t++)for(int u=head[t];u!=-1;u=next[u]){
                        int k=available(starts[u]);
                        if(k>t)return false;
                        free[k]=available(k+1);
                    }
                    return true;
                };
                // Most bounds are already tight. Probe the current endpoint
                // first, so a successful test needs only one matching.
                if(left<right && !can(left)){
                    int high=min(right,left+1),step=2;
                    while(high<right && !can(high)){
                        left=high;high=min(right,high+step);step*=2;
                    }
                    left++;
                    while(left<high){int mid=(left+high)/2;if(can(mid))high=mid;else left=mid+1;}
                }
                if(left>starts[v]){
                    starts[v]=left;++changed;
                    if(backwards)hi[v]=n-1-left;else lo[v]=left;
                }
            }
        }
        if(!changed)break;
    }
}
