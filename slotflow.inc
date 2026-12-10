// Assign mutually independent path segments to fixed slots. Nonadjacent slots
// have independent adjacency changes. The token term uses the incumbent's
// prefix and suffix totals, then the resulting cycles receive an exact score.
namespace slot_flow {
struct Search {
    route_guided::Search g;
    vector<int> slots,blocked,rank,which;
    int stamp=0;
    explicit Search(const vector<int>& a):g(a),blocked(n),rank(n),which(n,-1){iota(rank.begin(),rank.end(),0);}
    void pickSlots(int h,int pass){
        slots.clear();++stamp;
        shuffle(rank.begin(),rank.end(),rng);
        if(pass%4==0){
            int shift=g.pick(h+1);
            stable_partition(rank.begin(),rank.end(),[&](int j){return j%(h+1)==shift;});
        }
        for(int i:rank){
            if(i+h>n)continue;
            bool ok=true;for(int j=i;j<i+h;j++)if(blocked[j]==stamp){ok=false;break;}
            if(!ok)continue;
            slots.push_back(i);for(int j=max(0,i-1);j<min(n,i+h+1);j++)blocked[j]=stamp;
            for(int j=i;j<i+h;j++){
                for(int u:pred[g.a[j]])blocked[g.cur.pos[u]]=stamp;
                for(int u:succ[g.a[j]])blocked[g.cur.pos[u]]=stamp;
            }
        }
    }
    bool pass(int h,int pass,double until){
        pickSlots(h,pass);int m=slots.size();if(!m)return false;
        auto& c=g.cur;auto* a=g.a;
        double rate=g.costRate*(c.cost>.985*budget && pass%4==1?2.4:1.);
        vector<vector<double>> mat(m,vector<double>(m,1e30));
        vector<unsigned char> orientation(m*m);
        const array<array<int,3>,6> perms{{{0,1,2},{1,0,2},{0,2,1},{2,0,1},{1,2,0},{2,1,0}}};
        int tries=h==1?1:h==2?2:6;
        for(int i=0;i<m;i++){
            int l=slots[i];
            long long out=c.op[l+h]-c.op[l],pin=c.pp[l+h]-c.pp[l];
            for(int f=0;f<tries;f++){
                const auto &perm=perms[f];
                int low=0,high=n-h;long long qty=0,insideCost=0;double quality=0;
                for(int k=0;k<h;k++){
                    int u=a[l+perm[k]];
                    low=max(low,lo[u]-k);high=min(high,hi[u]-k);
                    for(int v:pred[u]){
                        int p=c.pos[v];
                        if(p<l)low=max(low,p+1-k);
                        else if(p<l+h && find(perm.begin(),perm.begin()+k,p-l)==perm.begin()+k){low=n+1;break;}
                    }
                    for(int v:succ[u]){int p=c.pos[v];if(p>=l+h)high=min(high,p-1-k);}
                    if(k)quality+=g.weight(a[l+perm[k-1]],u);
                    insideCost+=qty*P[u];qty+=O[u];
                }
                for(int j=0;j<m;j++){
                    int dest=slots[j];if(dest<low||dest>high)continue;
                    double edge=quality+g.weight(a[dest-1],a[l+perm[0]])+g.weight(a[l+perm[h-1]],a[dest+h]);
                    // For a slot crossing its former position, the source block
                    // disappears from the prefix, or the target slot appears.
                    long long cost=c.op[dest]*pin-out*c.pp[dest+h]+insideCost;
                    double value=rate*cost-edge;
                    if(value<mat[i][j]){mat[i][j]=value;orientation[i*m+j]=f;}
                }
            }
        }
        auto assign=assignment_search::cycleCover(mat,until);
        if(assign.empty())return false;
        auto next=c.a;
        auto fillSlot=[&](int i){
            int j=assign[i],f=orientation[i*m+j];auto& perm=perms[f];
            for(int k=0;k<h;k++)next[slots[j]+k]=a[slots[i]+perm[k]];
        };
        auto old=evaluate(c.a);vector<int> best;
        auto save=[&](){
            auto ev=evaluate(next);
            if(!ev.structural||ev.cost>budget)return;
            consider(next);
            double val=0;
            for(int i=0;i<=n;i++)val+=g.weight(i?next[i-1]:n,i<n?next[i]:n)-g.prevEdge[i];
            val-=(ev.cost-c.cost)*rate;
            if(val>1e-6 && val>bestMove){best=next;bestMove=val;}
        };
        for(int i=0;i<m;i++)fillSlot(i);
        bestMove=0;save();
        if(best.empty()){
            next=c.a;vector<unsigned char> seen(m);
            for(int i=0;i<m;i++)if(!seen[i]){
                bool changed=assign[i]!=i || orientation[i*m+i];
                if(!changed)continue;
                int j=i;do{seen[j]=1;fillSlot(j);j=assign[j];}while(j!=i);
                save();if(best.empty())next=c.a;else next=best;
            }
        }
        if(best.empty())return false;
        g.cur=route_search::Route(best);g.rebuild();return true;
    }
    double bestMove=0;
};
}
void slotFlow(vector<int> order,double until){
    if(n<5 || order.empty() || elapsed()>=until-.01 || evaluate(order).cost>budget)return;
    slot_flow::Search scan(order);
    int quiet=0;
    for(int r=0;elapsed()<until-.004;r++){
        int h=r%10<6?1:r%10<9?2:3;
        if(scan.pass(h,r,until))quiet=0;
        else if(++quiet>=4){
            scan.g.penalize(max(2,n/24));quiet=0;
        }
        if(r%70==69){scan.g.cur=route_search::Route(bestRoute);scan.g.rebuild();}
    }
}
